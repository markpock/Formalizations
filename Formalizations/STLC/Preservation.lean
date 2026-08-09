import Mathlib.Tactic
import Formalizations.STLC.Basic
import Formalizations.STLC.Lemmas

set_option relaxedAutoImplicit true

/--
Proving preservation by developing it over the various steps that substitution requires.
A ∧ B, A ∨ B, ¬ A, A → B, ∀ x : A, P x, ∃ x : A, P x
-/

lemma increment.preservesH : (Γ ⊢ arg : A) ->
  ∀ t : STLCT, (Γ.insertIdx cutoff t ⊢ arg ↑ 1 # cutoff : A) := by
  intro j t
  cases j <;> rw [STLC.shiftUp]
  case lit => exact HasType.lit
  case var =>
    split <;> apply HasType.var
    case isFalse n a h =>
      simp at h
      exact insertIdx.below.mp h a
    case isTrue n a h => exact insertIdx.above.mp h a
  case app argj fnj =>
    have ihf := preservesH fnj t (cutoff := cutoff)
    have iha := preservesH argj t (cutoff := cutoff)
    exact HasType.app ihf iha
  case abs T body T' j =>
    apply HasType.abs
    rw [insertIdx.cons]
    exact preservesH j t (cutoff := cutoff + 1)

theorem increment.preserves : (Γ ⊢ arg : A) -> ∀ t : STLCT, (t :: Γ ⊢ arg ↑ 1 : A) := by
  intro hyp t
  let almost := increment.preservesH (cutoff := 0) hyp t
  rw [List.insertIdx, List.modifyTailIdx] at almost
  exact almost

theorem insertToVar {Γ : List STLCT} :
  Γ.length >= i -> (Γ.insertIdx i T ⊢ STLC.var (base := base) i : T) := by
  intro h
  cases i <;> rw [List.insertIdx]
  case zero =>
    apply HasType.var
    simp
  case succ n =>
    apply HasType.var
    case a =>
    cases Γ
    case nil => contradiction
    case cons hd tl =>
      rw [List.modifyTailIdx]
      simp at h
      have ih := insertToVar (base := base) h (T := T)
      rw [<- List.modifyTailIdx, ←List.insertIdx]
      simp
      cases ih
      case var a => exact a

lemma substituteAt.preservesH
  {arg : STLC base} : (Γ ⊢ arg : A) ->
    (Γ.length >= cutoff) ->
    (Γ.insertIdx cutoff A ⊢ body : B) ->
    (Γ.insertIdx cutoff A ⊢ [cutoff → (arg ↑ 1 # cutoff)] body : B) := by
  intro argA lenhyp funArrow
  cases funArrow <;> rw [STLC.substituteAt]
  case lit => exact HasType.lit
  case var n j =>
    split
    case isTrue h =>
      rw [h] at j
      have := HasType.uniqueness (t := STLC.var (base := base) cutoff)
        (HasType.var j) (insertToVar lenhyp (T := A))
      rw [this]
      exact increment.preservesH argA (cutoff := cutoff) A
    case isFalse h =>
      apply HasType.var
      exact j
  case app arj fnj =>
    exact HasType.app (base := base)
      (preservesH argA lenhyp (base := base) fnj)
      (preservesH argA lenhyp (base := base) arj)
  case abs T body T' j =>
    simp_all
    apply HasType.abs
    have hm : T :: Γ.insertIdx cutoff A  = (T::Γ).insertIdx (cutoff + 1) A := by
      repeat rw [List.insertIdx]
      simp
    rw [hm]
    have : ((arg ↑ 1 # cutoff) ↑ 1) = (arg ↑ 1) ↑ 1 # (cutoff + 1) :=
      shift.lowerCutoff (c1 := 0) (c2 := cutoff) (by simp) |> Eq.symm
    rw [this]
    exact preservesH (increment.preserves argA T)
      (Nat.succ_le_succ lenhyp) j (Γ := T :: Γ)

theorem substituteAt.preserves :
  (Γ ⊢ arg : A) -> (A :: Γ ⊢ body : B) ->
  (A :: Γ ⊢ [0 → (arg ↑ 1)] body : B) :=
  fun h1 h2 => substituteAt.preservesH (cutoff := 0) h1 (by simp) h2

theorem decrement.preservesHVar :
  (Γ.insertIdx c A ⊢ arg ↑ 1 # n : B) -> LowerBound (arg ↑ 1 # n) c c ->
  (Γ ⊢ (arg ↑ 1 # n) ↓ 1 # c : B) := by
  intro h1 h2
  cases arg <;> rw [STLC.shiftUp]
  case lit =>
    rw [STLC.shiftDown]
    rw [STLC.shiftUp] at h1
    cases h1
    tauto
  case var x =>
    simp_all
    rw [STLC.shiftUp] at h1
    rw [STLC.shiftUp] at h2
    split at h1 <;> split at h2 <;> split <;> simp_all
    case isTrue.isTrue.isTrue =>
      rw [STLC.shiftDown]
      cases h1
      case var j =>
        cases h2 <;> split <;> apply HasType.var <;> simp_all
        case bvar.isTrue =>
          apply False.elim
          linarith
        case bvar.isFalse below =>
          exact insertIdx.below.mpr below j
        case fvar.isTrue.a above _discr =>
          exact insertIdx.above.mpr above j
        case fvar.isFalse.a =>
          apply False.elim
          linarith
    case isFalse.isFalse.isFalse =>
      rw [STLC.shiftDown]
      cases h1
      case var h1 j =>
        cases h2 <;> split <;> apply HasType.var <;> simp_all
        case bvar.isTrue.a below h =>
          apply False.elim
          linarith
        case bvar.isFalse.a below =>
          exact insertIdx.below.mpr below j
        case fvar.isTrue.a above h =>
          cases x
          case zero => contradiction
          case succ x =>
            simp
            exact insertIdx.above.mpr (Nat.le_of_lt_succ above) j
        case fvar.isFalse.a above h =>
          apply False.elim
          linarith
  case app fn arg =>
    rw [STLC.shiftUp] at h1
    rw [STLC.shiftUp] at h2
    cases h1
    case app T ja jf =>
      cases h2
      case app fnb argb =>
        apply HasType.app
        case t => exact T
        case fnj => exact preservesHVar jf fnb
        case argj => exact preservesHVar ja argb
  case abs T body =>
    rw [STLC.shiftDown]
    cases h1
    case abs TN j =>
      cases h2
      case abs jn =>
        rw [insertIdx.cons (Γ := Γ) (t := A) (c := c) (T := T)] at j
        apply HasType.abs
        exact preservesHVar j jn

theorem decrement.preservesH :
  (Γ.insertIdx c A ⊢ [c → arg ↑ 1] term : B) -> (notOccurs ([c → arg ↑ 1] term) c) ->
  (Γ ⊢ ([c → arg ↑ 1] term) ↓ 1 # c : B) := by
  intro h1 h2
  cases term <;> rw [STLC.substituteAt]
  case lit =>
    rw [STLC.substituteAt] at h1
    cases h1
    tauto
  case var x =>
    split
    case isTrue =>
      rw [STLC.substituteAt] at h1
      rw [STLC.substituteAt, notOccurs] at h2
      simp_all
      exact preservesHVar h1 h2
    case isFalse h =>
      rw [STLC.substituteAt] at h1
      rw [STLC.substituteAt, notOccurs] at h2
      simp_all
      cases h1
      case var j =>
        cases Nat.lt_or_gt_of_ne h
        case inl l =>
          rw [STLC.shiftDown]; simp; split
          case isTrue h =>
            exact (lt_self_iff_false x).mp (Trans.trans l h) |> False.elim
          case isFalse =>
            exact HasType.var $ insertIdx.below.mpr l j
        case inr g =>
          cases x
          case zero => simp_all
          case succ hm =>
          have := insertIdx.above.mpr (Nat.le_of_lt_succ g) j
          rw [STLC.shiftDown]; simp; split
          case isTrue => exact HasType.var this
          case isFalse hc =>
            simp at hc
            apply False.elim
            simp at g
            have : hm + 1 < hm + 1 := calc
              hm + 1 < c := hc
              c ≤ hm := g
              hm < hm + 1 := Nat.lt_succ_self hm
            exact (lt_self_iff_false (hm + 1)).mp this |> False.elim
  case abs T body =>
    rw [STLC.substituteAt] at h1
    rw [STLC.substituteAt] at h2
    rw [notOccurs] at h2
    cases h2
    case abs boundBody =>
      cases h1
      case abs typeJ =>
        apply HasType.abs
        rw [← notOccurs] at boundBody
        exact preservesH (insertIdx.cons ▸ typeJ) (boundBody)
  case app fn ar =>
    cases h1
    case app T j1 j2 =>
      rw [notOccurs] at h2
      cases h2
      case app bd2 bd1 =>
        rw [← notOccurs] at bd1
        rw [← notOccurs] at bd2
        apply HasType.app
        case t => exact T
        case fnj => exact preservesH j2 bd2
        case argj => exact preservesH j1 bd1

theorem decrement.preserves : (A :: Γ ⊢ [0 → arg ↑ 1] body : B) ->
  (notOccurs ([0 → arg ↑ 1] body) 0) ->
  (Γ ⊢ ({0 → arg} body) : B) := fun h1 h2 => preservesH h1 h2

-- The substitution lemma.
theorem substitution.preserves :
  (A :: Γ ⊢ body : T) -> (Γ ⊢ arg : A) ->
  (Γ ⊢ {0 → arg} body : T)
 := by
  intro h1 h2
  rw [STLC.substitutionAt]
  exact decrement.preserves
    (substituteAt.preserves h2 h1)
    (notOccurs.substituteAt notOccurs.occursIncrement)

theorem Reduces.preserves :
  (Γ ⊢ t : T) -> (t ==> t') -> (Γ ⊢ t' : T) := by
  intro j; revert t'
  induction j <;> (intro t' step; cases step)
  case app.eApp1 CTX TD TC fn arg fnJ argJ fnjIH argjIH fn' step =>
    exact HasType.app (fnjIH step) argJ
  case app.eApp2 argJ argjIH arg TD body fnJ fnjIH step =>
    exact HasType.app fnJ (argjIH step)
  case app.eAppAbs argJ argjIH TD body fnJ fnjIH val =>
    cases fnJ; case abs T bodyJ =>
    exact substitution.preserves bodyJ argJ

theorem Evaluates.preserves :
  (Γ ⊢ t : T) -> (t ==>* t') -> (Γ ⊢ t' : T) := by
  intro j rtc
  induction rtc
  tauto
  case cons step _ ih => exact ih (Reduces.preserves j step)
