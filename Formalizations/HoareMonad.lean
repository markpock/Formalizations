import Mathlib.Tactic

class HoareMonad
  {pre : Sort u}
  (M : pre -> (χ : Sort u1) -> (χ -> pre) -> Sort u2) where
  implies : (p : pre) -> (p' : pre) -> Sort u3
  consequence : (prew : implies P' P) -> (m : M P c Q) -> (postw : ∀ v, implies (Q v) (Q' v)) ->
    M P' c Q'
  ret : (c : χ) -> M (Q c) χ Q
  bind : (k1 : M P a Q) -> (k2 : ∀ c, M (Q c) b R) -> M P b R

def HMonad.{u1, u2} (pre : Sort u) := pre -> (χ : Sort u1) -> (χ -> pre) -> Sort u2
-- A HPure is a computation that when P is true, produces a c that satisfies Q.
def HPure : HMonad Prop := λ P χ Q => P -> { c : χ // Q c }

instance : HoareMonad HPure where
  implies p p' := p -> p'
  consequence prew m postw := by
    rename_i P' P c Q Q'
    unfold HPure at *
    intro p'
    have ⟨cv, q⟩ := m $ prew p'
    constructor
    apply postw
    assumption
  ret c := by
    intro post
    constructor
    apply post
  bind m k := by
    unfold HPure at *
    intro p
    have ⟨cv, qcv⟩ := m p
    apply k
    apply qcv

def HPure.consequencePre (imp : P' -> P) (m : HPure P c Q) : HPure P' c Q := by
  apply HoareMonad.consequence
  assumption
  assumption
  intro v
  exact id

example : HPure True Nat (· > 5) := by
  have := HoareMonad.ret (χ := Nat) 6 (M := HPure) (Q := λ x => x > 5)
  apply HPure.consequencePre
  case m => exact this
  case imp => intro; simp

def Store (σ : Type) : Type := String -> σ
def Store.update (st : Store σ) (s : String) (x : σ) : Store σ :=
  λ s' => if s = s' then x else st s'
-- A HState is a computation that when P is true, produces a c and a store that satisfy Q.

def HStore (σ : Type) : HMonad (Store σ -> Prop) := λ P χ Q =>
  (s : Store σ) -> P s -> { tp : χ × Store σ // Q tp.1 tp.2 }

def HStore.get (s : String) : HStore σ (λ st => Q (st s) st) σ Q := by
  unfold HStore
  intro st Qs
  constructor
  case val => exact ⟨st s, st⟩
  case property => simp; apply Qs
def HStore.set (s : String) (x : σ) : HStore σ (Q () $ ·.update s x) Unit Q := by
  unfold HStore
  intro st Pst
  constructor
  case val => exact ((), st.update s x)
  case property => simp; assumption


instance : HoareMonad (HStore σ) where
  implies p p' := ∀ s : Store σ, p s -> p' s
  consequence prew m postw := by
    rename_i P' P c Q Q'
    unfold HStore at *
    intro st p'
    apply prew at p'
    apply m st at p'
    have ⟨v, qv⟩ := p'
    exact ⟨v, postw _ _ qv⟩
  ret c := by
    unfold HStore
    intro st Qst
    exact ⟨(c, st), Qst⟩
  bind x k := by
    intro st Pst
    apply x at st
    apply st at Pst
    have ⟨(v, st'), Qv⟩ := Pst
    simp at Qv
    apply k at v
    apply v at st'
    apply st' at Qv
    assumption

lemma HStore.implies.idemp : ∀ q, HoareMonad.implies (M := HStore (Option Nat)) q q :=
  by intro; unfold HoareMonad.implies instHoareMonadForallStorePropHStore; simp

example : StateM (Store (Option Nat)) Nat := do
  modify λ s => s.update "x" (some 3)
  let r := (<- get) "x"
  return r.getD 0
/-
{ ⊤ }
  set "x" 3
  r <- get "x"
  return r.getD 0
{ λ r st => st "x" = some r /\ r = 3 }

StateM (String -> Option Nat) :
  set "x" 3
  r <- get "x"
  return r.getD 0
-/
example : HStore (Option Nat) (λ _ => True) Nat (λ r st => st "x" = some r ∧ r = 3) := by
  apply HoareMonad.bind
  case k2 =>
    intro (opt : Option ℕ)
    apply HoareMonad.ret (M := HStore (Option Nat))
      (Q := λ r st => st "x" = some r ∧ r = 3) (c := opt.getD 0)
  case k1 =>
    apply HoareMonad.consequence
    case prew => apply HStore.implies.idemp
    case Q => exact λ (r : Option ℕ) (st : Store (Option ℕ)) => st "x" = r ∧ r = some 3
    case postw =>
      unfold HoareMonad.implies instHoareMonadForallStorePropHStore; simp
      intros v s h1 h2
      simp_all
    case m =>
      apply HoareMonad.bind
      case k2 =>
        intro; apply HStore.get (σ := Option Nat) "x"
      case k1 =>
        apply HoareMonad.consequence
        case prew => apply HStore.implies.idemp
        case Q => exact λ _ st => st "x" = some 3
        case postw =>
          intro; unfold HoareMonad.implies instHoareMonadForallStorePropHStore; simp
        case m =>
          have := HStore.set (Q := λ _ st => st "x" = some 3) "x" $ some 3
          unfold Store.update at this
          simp at this
          apply this
