def K : α -> β -> α := (λ _ => ·)

namespace Imp

class Evaluable (α : Type u) (β : outParam (Type v)) where
  eval : α -> β

class EvaluableUnder (α : Type u) (β : semiOutParam (Type v)) (χ : outParam (Type w)) where
  eval : α -> β -> χ

instance [EvaluableUnder α β χ] : Evaluable α (β -> χ) where
  eval a := EvaluableUnder.eval a

notation:max "⟦" a "⟧" => Evaluable.eval a
notation:max "⟦" a "|" e "⟧" => EvaluableUnder.eval a e

class Assignable (α : Type _) (β : Type _) (χ : Type _) (δ : Type _) where
  assign : α -> β -> χ -> δ

notation:max e "[" x ":=" v "]" => Assignable.assign e x v

@[reducible] def Name := String
def Environment := Name -> Nat

namespace Environment
def empty : Environment := K 0
def update (e : Environment) (s : Name) (n : Nat) : Environment :=
  fun x => if x = s then n else e x
instance : EmptyCollection Environment where
  emptyCollection := Environment.empty

instance : Assignable Environment Name Nat Environment where
  assign e s n := e.update s n
end Environment

namespace Expression

inductive Arith where
  | var (s : Name)
  | const (n : Nat)
  | add (a b : Arith)
  | sub (a b : Arith)
  | mul (a b : Arith)

namespace Arith

def eval (a : Arith) (e : Environment) : Nat :=
  match a with
  | .var s => e s
  | .const n => n
  | .add a b => eval a e + eval b e
  | .sub a b => eval a e - eval b e
  | .mul a b => eval a e * eval b e

instance : EvaluableUnder Arith Environment Nat where
  eval a e := eval a e

end Arith

inductive Boolean where
  | true
  | false
  | eq (a b : Arith)
  | lt (a b : Arith)
  | not (p : Boolean)
  | and (p q : Boolean)

namespace Boolean

def eval (p : Boolean) (e : Environment) : Bool :=
  match p with
  | .true => .true
  | .false => .false
  | .eq a b => ⟦a | e⟧ = ⟦b | e⟧
  | .lt a b => ⟦a | e⟧ < ⟦b | e⟧
  | .not p => !eval p e
  | .and p q => eval p e && eval q e

instance : EvaluableUnder Boolean Environment Bool where
  eval p e := eval p e

end Boolean

end Expression

inductive Command where
  | skip
  | assign (s : Name) (a : Expression.Arith)
  | seq (c₁ c₂ : Command)
  | if (p : Expression.Boolean) (bt bf : Command)
  | while (p : Expression.Boolean) (c : Command)

notation:60 c₁ ";;" c₂ => Command.seq c₁ c₂

namespace Command

/-- Big-step natural semantics for commands. -/
inductive Evaluates : Environment -> Command -> Environment -> Type where
  | skip {e} :
    Evaluates e .skip e
  | assign {e s a} :
    Evaluates e (.assign s a) e[s := ⟦a | e⟧]
  | seq {e₁ c₁ e₂ c₂ e₃} :
    Evaluates e₁ c₁ e₂ ->
    Evaluates e₂ c₂ e₃ ->
    Evaluates e₁ (.seq c₁ c₂) e₃
  | if {e p bt bf e'} :
    Evaluates e (if ⟦p | e⟧ then bt else bf) e' ->
    Evaluates e (.if p bt bf) e'
  | while {e p c e'} :
    Evaluates e (if ⟦p | e⟧ then c ;; .while p c else .skip) e' ->
    Evaluates e (.while p c) e'

namespace Evaluates

/-- Command evaluation is deterministic -- that is, there is a unique result for each input.  -/
theorem deterministic :
  ∀ {e c e₁}, Evaluates e c e₁ ->
  ∀ {e₂}, Evaluates e c e₂ ->
  e₁ = e₂ := by
  intros e c e₁ h₁
  induction h₁ <;> (intro e₂ h₂; cases h₂; try grind; try simp_all)
  case if.if ih _ => apply ih; assumption
  case while.while ih j => apply ih; assumption
  case seq e' c1 e2 c2 e3 j1 j2 ih1 ih2 en j3 j4 =>
    apply ih2
    have : en = e2 := by symm; apply ih1; assumption
    subst this; assumption

/-- There is a unique reduction sequence associated with evaluating each command. -/
theorem unique :
  ∀ j₁ j₂ : Evaluates e c e', j₁ = j₂ := by
  intros j₁ j₂
  induction j₁ <;> cases j₂ <;> try grind <;> try simp_all
  case if.if ih _ => simp_all; apply ih
  case while.while ih j => simp_all; apply ih
  case seq e' c1 e3 c2 e2 j1 j2 ih1 ih2 e1 j3 j4 =>
    have := deterministic j1 j3; subst this
    simp_all; constructor
    · apply ih1
    · apply ih2

end Evaluates

end Command

end Imp
