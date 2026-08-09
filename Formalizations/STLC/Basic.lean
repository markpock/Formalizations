import Mathlib.Tactic

set_option relaxedAutoImplicit true
/--
The basic theory of the simply typed lambda calculus along with some
fundamental utilities.
-/

inductive STLCT :=
| atom : STLCT
| arrow : STLCT -> STLCT -> STLCT
deriving DecidableEq

def STLCT.toString (t : STLCT) : String :=
  match t with
  | .atom => "𝔹"
  | .arrow t t' => s!"{t.toString} → {t'.toString}"

instance : ToString STLCT where toString := STLCT.toString

inductive STLCS (base : Type) :=
| lit : base -> STLCS base
| var : String -> STLCS base
| abs : String -> STLCT -> STLCS base -> STLCS base
| app : STLCS base -> STLCS base -> STLCS base

inductive STLC (base : Type) :=
| lit : base -> STLC base
| var : Nat -> STLC base
| abs : STLCT -> STLC base -> STLC base
| app : STLC base -> STLC base -> STLC base

def STLCS.toSTLCHelper (t : STLCS base) (context : List String)
  : STLC base × List String :=
  match t with
  | .lit x => (STLC.lit x, context)
  | .var s => match context.idxOf? s with
    | .some n => ⟨STLC.var n, context⟩
    | .none => (STLC.var context.length, context ++ [s])
  | .abs s typ body =>
    let ⟨t', context'⟩ := body.toSTLCHelper (s::context)
    ⟨STLC.abs typ t', match context' with | [] => [] | _::xs => xs⟩
  | .app fn arg =>
    let ⟨fn' , context' ⟩ := fn.toSTLCHelper  context
    let ⟨arg', context''⟩ := arg.toSTLCHelper context'
    ⟨STLC.app fn' arg', context''⟩
def STLCS.toSTLC (t : STLCS base) := (t.toSTLCHelper []).fst

inductive HasType : List STLCT -> STLC base -> STLCT -> Prop :=
| lit : HasType _ (STLC.lit b) STLCT.atom
| var : l[n]? = some t -> HasType l (STLC.var n) t
| abs : HasType (t::l) body t' -> HasType l (STLC.abs t body) (STLCT.arrow t t')
| app {fn arg : STLC base} (fnj : HasType l fn (STLCT.arrow t t')) (argj : HasType l arg t) :
  HasType l (STLC.app fn arg) t'
notation:10 Γ " ⊢ " e " : " τ => HasType Γ e τ

def STLC.checkHelper (term : STLC base) (Γ : List STLCT) :
  Except String (Σ' T : STLCT, Γ ⊢ term : T) :=
  match term with
  | .lit _ => Except.ok ⟨STLCT.atom, HasType.lit⟩
  | .var x =>
    match h : Γ[x]? with
    | none => Except.error "Variable not found in context."
    | some t => Except.ok ⟨t, HasType.var h⟩
  | .abs t body =>
    body.checkHelper (t::Γ) |> .map (
      fun ⟨t', pf⟩ => ⟨STLCT.arrow t t', HasType.abs pf⟩
    )
  | .app fn arg => do
    let ⟨fnt, pffn⟩ <- fn.checkHelper Γ
    match fnt with
    | STLCT.arrow t t' =>
      let ⟨argt, pfarg⟩ <- arg.checkHelper Γ
      if h : argt = t then
        Except.ok ⟨t', HasType.app pffn (h ▸ pfarg)⟩
      else Except.error s!"Function expected argument type {t} but found {argt} instead."
    | _ => Except.error s!"Tried to apply a value of non-function type {fnt}."
def STLC.check (t : STLC base) : Except String STLCT := (t.checkHelper []).map PSigma.fst

theorem HasType.uniqueness : HasType l t T -> HasType l t T' -> T = T' := by
  intro h1 h2
  cases h1 <;> cases h2 <;> repeat rfl
  case var.var h1 h2 => rw [h2] at h1; simp at h1; exact h1.symm
  case abs.abs ht _ ht'=> rw [uniqueness ht ht']
  case app.app arg1 fn1 _ arg2 fn2 =>
    have ih2 := uniqueness fn1 fn2
    rw [uniqueness arg1 arg2] at ih2
    simp at ih2
    exact ih2

theorem checkComplete : (Γ ⊢ t : any) -> ∃ T, t.checkHelper Γ = Except.ok T := by
  intro h
  cases h <;> rw [STLC.checkHelper]
  case lit => simp
  case var n pf =>
    split; case h_1 heq => rw [heq] at pf; simp at pf
    simp
  case abs t body t' j =>
    rw [Except.map.eq_def]; split
    case h_1 x heq =>
      have ⟨_, pf⟩ := checkComplete j
      rw [heq] at pf
      contradiction
    case h_2 pf _ => simp
  case app T fn arg j1 j2 =>
    simp; repeat rw [bind, Monad.toBind, Except.instMonad]; simp; repeat rw [Except.bind.eq_def]
    split
    case h_1 heq =>
      have ⟨_, pf⟩ := checkComplete j2
      rw [pf] at heq; simp at heq
    case h_2 x2 a _ =>
      split
      case h_2 falsum =>
        exact falsum T any j2 (HasType.uniqueness a.snd j2) (proof_irrel_heq a.snd j2) |> False.elim
      case h_1 =>
        rw [Except.bind.eq_def]
        split
        case h_2 TN TN' pffn _ _ ex a _ =>
          split; repeat simp
          case isFalse hn =>
            have := HasType.uniqueness pffn j2
            simp at this
            rw [this.left] at hn
            have := HasType.uniqueness j1 a.snd
            exact hn.elim this.symm
          case isTrue =>
            apply HasType.app (t := TN)
            exact pffn
            have := HasType.uniqueness pffn j2
            simp at this
            rw [this.left]
            exact j1
        case h_1 heq =>
          have ⟨_, ih⟩ := checkComplete j1
          rw [ih] at heq
          contradiction

namespace STLC

def shiftUp (expression : STLC base) (amount : Nat) (cutoff : Nat) : STLC base :=
  match expression with
  | .var n => if n >= cutoff then STLC.var (n + amount) else STLC.var n
  | .lit x => .lit x
  | .abs T body => STLC.abs T $ shiftUp body amount (cutoff + 1)
  | .app fn arg => STLC.app (shiftUp fn amount cutoff) (shiftUp arg amount cutoff)

def shiftDown (expression : STLC base) (amount : Nat) (cutoff : Nat) : STLC base :=
  match expression with
  | .var n => if n >= cutoff then STLC.var (n - amount) else STLC.var n
  | .lit x => .lit x
  | .abs T body => STLC.abs T $ shiftDown body amount (cutoff + 1)
  | .app fn arg => STLC.app (shiftDown fn amount cutoff) (shiftDown arg amount cutoff)

def shift (t : STLC base) := (shiftUp t · 0)

def shift1 (t : STLC base) := shift t 1

notation t:90 " ↑ " n:90 " # " m:90 => shiftUp t n m
notation:90 e " ↑ " amt => shiftUp e amt 0
notation t:90 " ↓ " n:90 " # " m:90 => shiftDown t n m
notation:90 e " ↓ " amt => shiftDown e amt 0

def substituteAt (expression argument : STLC base) (var : Nat) : STLC base :=
  match expression with
  | .var n => if n = var then argument else STLC.var n
  | .lit x => .lit x
  | .abs T body => STLC.abs T $ body.substituteAt (argument ↑ 1) (var + 1)
  | .app fn arg => STLC.app (fn.substituteAt argument var) (arg.substituteAt argument var)

def substitute (t : STLC base) := (substituteAt t · 0)

notation "[" v:90 " → " a:90 "] " t:90 => STLC.substituteAt t a v

def substitutionAt (t a : STLC base) (n : Nat) := (([n → a ↑ (n + 1)] t) ↓ 1 # n)
def substitution (t a : STLC base) := substitutionAt t a 0
notation "{" v:90 " → " a:90 "} " t:90 => substitutionAt t a v
notation fn:50 " @ " arg:50 => STLC.app fn arg

end STLC

inductive value : STLC base -> Prop :=
| lit : value (.lit _)
| abs : value (.abs _ _)

namespace value
theorem notVar : ¬ value (base := base) (.var x) := by intro h; cases h
theorem notApp : ¬ value (.app fn arg) := by intro h; cases h
end value

inductive Reduces : STLC base -> STLC base -> Prop :=
| eApp1 : Reduces fn fn' -> Reduces (STLC.app fn arg) (STLC.app fn' arg)
| eApp2 : Reduces arg arg' ->
  Reduces ((STLC.abs T body) @ arg) ((STLC.abs T body) @ arg')
| eAppAbs {val : value arg} : Reduces
  ((STLC.abs T body) @ arg)
  ({0 → arg} body)

infixr:62 " ==> " => Reduces

namespace inversion

theorem app :
  (Γ ⊢ (STLC.app fn arg) : T) ->
  ∃ T' : STLCT, (Γ ⊢ fn : T'.arrow T) ∧ (Γ ⊢ arg : T') := by
  intro h
  cases h
  case app T' j1 j2 => exact ⟨T', j2, j1⟩

theorem arrowValue {t : STLC base} :
  value t -> HasType Γ t (STLCT.arrow T T') ->
  ∃ body : STLC base, t = STLC.abs T body := by
  intro val j
  cases j
  case abs body' => simp
  case app | var => contradiction

end inversion

theorem progress {t : STLC base} : ([] ⊢ t : T) -> value t ∨ ∃ t' : STLC base, t ==> t' := by
  intro h
  generalize h' : [] = x at h
  induction h
  case lit => left; exact value.lit
  case var contra => subst h'; simp at contra
  case abs => left; exact value.abs
  case app l fn tn tn' arg fnj argj ihfn iharg =>
    subst h'
    right
    cases ihfn rfl
    case h.inr step =>
      let ⟨fn', pf⟩ := step
      exact ⟨fn'.app arg, Reduces.eApp1 pf⟩
    case h.inl val =>
      have ⟨body, isAbs⟩ := inversion.arrowValue val fnj
      rw [isAbs]
      cases iharg rfl
      case inr step =>
        let ⟨arg', pf⟩ := step
        exact ⟨(STLC.abs fn body).app arg', Reduces.eApp2 pf⟩
      case inl val' =>
        constructor
        case w =>
          exact ((body.substitute (arg ↑ 1)) ↓ 1)
        case h =>
          exact Reduces.eAppAbs (val := val')

theorem value.notStep {t : STLC base} : ([] ⊢ t : T) ->
  (value t <-> ¬∃ t' : STLC base, t ==> t') := by
  intro h
  constructor
  case mp =>
    intro val hyp
    let ⟨t', step⟩ := hyp
    cases val <;> cases h <;> cases hyp <;> cases step
  case mpr =>
    intro hyp
    have := progress h
    simp_all

def stepComplete : (t : STLC base) -> (∃ T : STLCT, [] ⊢ t : T) ->
  Except (PLift (¬∃ t' : STLC base, t ==> t')) (Σ' t' : STLC base, t ==> t') :=
  fun t j => match t with
  | .lit _ | .var _ | .abs _ _ => Except.error (PLift.up $ by tauto)
  | .app fn arg =>
    let js : (∃ TA : STLCT, [] ⊢ arg : TA) ∧ (∃ TA TR : STLCT, [] ⊢ fn : TA.arrow TR) := by
      have ⟨T, j⟩ := j
      have ⟨T', pf1, pf2⟩ := inversion.app j
      tauto
    let ⟨arj, fnj⟩ := js
    match stepComplete fn (fnj.elim (fun x y => y.elim (fun z a => ⟨x.arrow z, a⟩))) with
    | .ok ⟨fn', pf⟩ => .ok ⟨STLC.app fn' arg, Reduces.eApp1 pf⟩
    | .error (PLift.up x) =>
      have _ : ∃ T : STLCT, ∃ body : STLC base, fn = STLC.abs T body := by
        have ⟨T', _, pf⟩ := fnj
        have := (value.notStep pf).mpr x
        exact ⟨T', inversion.arrowValue this pf⟩
      match fn with
      | .abs TA body =>
        match stepComplete arg arj with
        | .ok ⟨arg', pf⟩ => .ok ⟨STLC.app (.abs TA body) arg', Reduces.eApp2 pf⟩
        | .error (PLift.up y) =>
          have valueArg : value arg := (by
            have ⟨a, b⟩ := arj
            have := value.notStep b
            exact this.mpr y
          )
          Except.ok ⟨{0 → arg} body, Reduces.eAppAbs (val := valueArg)⟩
      | .lit _ | .app _ _ | .var _ => by
        apply False.elim
        tauto

instance (t : STLC base) (h : [] ⊢ t : T) : Decidable (∃ t' : STLC base, t ==> t') :=
  match stepComplete t ⟨T, h⟩ with
  | .ok ⟨t', pf⟩ => Decidable.isTrue ⟨t', pf⟩
  | .error (PLift.up pf) => Decidable.isFalse pf

theorem Reduces.uniqueness : ([] ⊢ t : T) -> t ==> t1 -> t ==> t2 -> t1 = t2 := by
  intro j r1; revert T t2
  induction r1 <;> (
    intro T t' j r2
    have ⟨Domain, fnJ, argJ⟩ := inversion.app j; clear j
  )
  case eApp1 fn fn' arg red IH =>
    cases r2 <;> try (cases red; done)
    case eApp1 fn'2 red' =>
      congr; apply IH fnJ red'
  case eApp2 arg arg' Domain body red IH =>
    cases r2
    case eApp1 red' => cases red'
    case eApp2 arg'2 red' => congr; apply IH argJ red'
    case eAppAbs val =>
      exfalso; exact value.notStep argJ |>.mp val ⟨arg', red⟩
  case eAppAbs val =>
    cases r2
    case eApp1 red' => cases red'
    case eApp2 arg'2 red' =>
      exfalso; exact value.notStep argJ |>.mp val ⟨arg'2, red'⟩
    case eAppAbs => rfl

def step : (t : STLC base) -> ([] ⊢ t : T) -> Option (Σ' t', t ==> t') :=
  fun t j => match (stepComplete t ⟨T, j⟩) with
  | .ok x => some x
  | .error _ => none

theorem stepDecides : t ==> t' -> step t j = some ⟨t', pf⟩ := by
  intro s
  rw [step]
  split
  case h_1 x _ =>
    let ⟨a, b⟩ := x
    have := Reduces.uniqueness j s b
    subst this
    simp
  case h_2 f _ =>
    cases f
    case up down _ =>
      apply False.elim
      exact down ⟨t', s⟩

inductive Evaluates : STLC base -> STLC base -> Prop :=
| refl : Evaluates t t
| cons : (t ==> t') -> Evaluates t' t'' -> Evaluates t t''

infixr:62 " ==>* " => Evaluates

namespace Evaluates

theorem liftAppFn :
  (fn ==>* fn') -> (fn.app arg ==>* fn'.app arg) := by
  intro fnrtc
  induction fnrtc
  tauto
  case cons t2 _ _ _ _ =>
    apply cons
    case t' => exact t2.app arg
    case a => tauto
    case a => tauto

theorem liftAppArg :
  (arg ==>* arg') -> ((STLC.abs T body).app arg ==>* (STLC.abs T body).app arg') := by
  intro argrtc
  induction argrtc
  tauto
  case cons t2 _  _ _  _  =>
    apply cons
    case t' => exact (STLC.abs T body).app t2
    case a => tauto
    case a => tauto

theorem append :
  (t₁ ==>* t₂) -> (t₂ ==>* t₃) -> (t₁ ==>* t₃) := by
  intro h1 h2
  induction h1 <;> induction h2
  repeat tauto

theorem push :
  (t₁ ==>* t₂) -> (t₂ ==> t₃) -> (t₁ ==>* t₃) := by
  intro h1 h2
  induction h1
  repeat tauto

theorem tl :
  ([] ⊢ t : T) ->
  (t ==> t') -> (t ==>* t'') -> t ≠ t'' -> t' ==>* t'' := by
  intro j1 step chain neq
  cases chain
  case refl => contradiction
  case cons inter step' chain2 =>
    have := Reduces.uniqueness j1 step step'
    subst this
    exact chain2

end Evaluates

lemma weakeningH {Γ Γ' : List α} {n : Nat} : Γ[n]? = some x -> (Γ ++ Γ')[n]? = some x := by
  intro h
  cases Γ
  case nil => simp; contradiction
  case cons hd tl =>
    simp
    cases n
    simp_all
    simp_all
    exact weakeningH h

theorem weakening : (Γ ⊢ t : T) -> (Γ ++ Γ' ⊢ t : T) := by
  intro h
  cases h <;> try tauto
  case var n lh =>
    apply HasType.var
    exact weakeningH lh
  case abs T body _ j =>
    apply HasType.abs
    have : T :: (Γ ++ Γ') = ((T :: Γ) ++ Γ') := by simp
    rw [this]
    exact weakening j
  case app fnj argj =>
    apply HasType.app
    exact weakening argj
    exact weakening fnj
