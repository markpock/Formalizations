import Mathlib.Tactic
import Formalizations.STLC.Basic
import Batteries

set_option relaxedAutoImplicit true


namespace insertIdx

/--
Helpful lemmas pertaining to insertIdx, which is used to describe the behavior
of an abstracted type under other abstractions in inductive hypotheses.
-/


theorem cons : T :: Γ.insertIdx c t = (T :: Γ).insertIdx (c + 1) t := by simp


lemma below.mp {Γ : List α} : n < cutoff ->
  Γ[n]? = some e -> (Γ.insertIdx cutoff x)[n]? = some e := by
  intro hyp h
  cases Γ <;> cases cutoff <;> repeat contradiction
  case cons.succ hd tl k =>
    rw [List.insertIdx]
    cases n
    case zero =>
      simp at h
      rw [h]
      simp
    case succ n' =>
      simp_all
      exact mp hyp h

lemma below.mpr {Γ : List α} : n < cutoff ->
  (Γ.insertIdx cutoff x)[n]? = some e -> Γ[n]? = some e := by
  intro l h
  cases n <;> cases cutoff
  case zero =>
    contradiction
  case zero =>
    contradiction
  case zero =>
    cases Γ
    case nil => contradiction
    case cons hd tl =>
      rw [List.insertIdx, List.modifyTailIdx, List.modifyTailIdx.go] at h
      simp at h
      simp
      exact h
  case succ n1 n2 =>
    cases Γ
    case nil => contradiction
    case cons hd tl =>
      rw [List.insertIdx, List.modifyTailIdx, List.modifyTailIdx.go] at h
      simp at h
      simp
      rw [<- List.modifyTailIdx, ←List.insertIdx] at h
      simp at l
      exact mpr l h

theorem below {Γ : List α} : n < cutoff ->
  (Γ[n]? = some e <-> (Γ.insertIdx cutoff x)[n]? = some e) := by
  intro h
  exact ⟨below.mp h, below.mpr h⟩

lemma above.mp {Γ : List α} : n >= cutoff -> Γ[n]? = some e ->
  (Γ.insertIdx cutoff x)[n + 1]? = some e := by
  intro h hyp
  cases Γ <;> cases cutoff <;> repeat contradiction
  case cons.succ hd tl k =>
    rw [List.insertIdx, List.modifyTailIdx]
    cases n
    case zero => contradiction
    case succ n' =>
      simp_all
      exact mp h hyp
  case cons.zero hd tl =>
    rw [List.insertIdx, List.modifyTailIdx, List.modifyTailIdx.go]
    simp_all

lemma above.mpr {Γ : List α} : n >= cutoff -> (Γ.insertIdx cutoff x)[n + 1]? = some e ->
  Γ[n]? = some e := by
  intro h1 h2
  cases n <;> cases cutoff <;> cases Γ <;> simp_all
  case succ.succ.cons n1 n2 hd tl => exact mpr h1 h2

theorem above {Γ : List α} : n >= cutoff ->
  (Γ[n]? = some e <-> (Γ.insertIdx cutoff x)[n + 1]? = some e) := by
  intro h
  exact ⟨above.mp h, above.mpr h⟩

end insertIdx

/--
An upper bound on all variables occurring in the term. Useful for
identifying closed-ness of the term.
-/
inductive UpperBound : STLC base -> Nat -> Prop :=
| lit : UpperBound (.lit _) k
| var {lt : n < k} : UpperBound (.var n) k
| abs : UpperBound body (n + 1) -> UpperBound (.abs _ body) n
| app : UpperBound fn n -> UpperBound arg n -> UpperBound (.app fn arg) n

namespace UpperBound

def trans : ∀ {a : STLC base} {b c : Nat}, UpperBound a b → b ≤ c → UpperBound a c := by
  intro a b c hyp le
  cases hyp
  case lit => tauto
  case var n lt => exact UpperBound.var (lt := Trans.trans lt le)
  case abs body bound =>
    apply abs
    exact bound.trans (Nat.add_le_add_right le 1)
  case app fn arg b1 b2 =>
    apply app
    exact trans b1 le
    exact trans b2 le

instance : Trans (UpperBound (base := base)) (· <= ·) UpperBound where trans := UpperBound.trans

def get : STLC base -> Nat :=
  fun t => match t with
  | .lit _ => 0
  | .var n => n + 1
  | .abs _ body => UpperBound.get body - 1
  | .app fn arg => max (UpperBound.get fn) (UpperBound.get arg)

theorem getBounds : UpperBound t (UpperBound.get t) := by
  cases t <;> rw [get]
  case lit _ => tauto
  case var a => exact UpperBound.var (lt := by simp)
  case abs body =>
    apply UpperBound.abs
    have := UpperBound.getBounds (t := body)
    exact this.trans le_tsub_add
  case app fn arg =>
    apply UpperBound.app
    exact UpperBound.trans (UpperBound.getBounds (t := fn)) (by simp)
    exact UpperBound.trans (UpperBound.getBounds (t := arg)) (by simp)

theorem least : UpperBound t n -> UpperBound.get t <= n := by
  intro hyp
  induction hyp <;> rw [get]
  case lit => simp
  case var lt => exact lt
  case abs ih => exact Nat.sub_le_sub_right ih 1
  case app ih1 ih2 => exact Nat.max_le_of_le_of_le ih1 ih2

end UpperBound

def closed (t : STLC base) := UpperBound t 0

namespace shift
/--
Lemmas pertaining to equalities among various shifts up and down.
-/

@[simp] theorem zero : t ↑ 0 # c = t := by
  cases t <;> rw [STLC.shiftUp]
  case var => simp
  case app fn arg =>
    rw [zero (t := fn) (c := c), zero (t := arg) (c := c)]
  case abs T body => rw [zero (t := body) (c := c + 1)]

lemma sameCutoffVar {n m : Nat} :
  ((STLC.var (base := base) x) ↑ (↑n) # c) ↑ (↑m) # c =
  (STLC.var (base := base) x) ↑ (↑(n + m)) # c  := by
  rw [STLC.shiftUp, STLC.shiftUp]
  split <;> rw [STLC.shiftUp] <;> split
  case isFalse.isFalse => rfl
  case isTrue.isTrue =>
    simp
    exact Nat.add_assoc x n m
  case isFalse.isTrue =>
    contradiction
  case isTrue.isFalse h1 h2 =>
    simp_all
    linarith

@[simp] theorem sameCutoff {n m : Nat} :
  (t ↑ n # c) ↑ m # c = t ↑ (n + m) # c := by
  induction t generalizing c
  case lit => rfl
  case var x =>
    exact sameCutoffVar
  case app fn arg =>
    repeat rw [STLC.shiftUp]
    simp; tauto
  case abs T body ih =>
    repeat rw [STLC.shiftUp]
    simp
    exact ih (c := c + 1)

lemma sameCutoffSubVar {n m : Nat} {hyp : n >= m} :
  ((STLC.var (base := base) x) ↑ n # c) ↓ m # c = (STLC.var x) ↑ (n - m) # c := by
  rw [STLC.shiftUp]
  simp
  split
  case isTrue h =>
    rw [STLC.shiftDown]
    simp
    have : (c ≤ x + n) := Nat.le_add_right_of_le h
    split
    case isTrue =>
      rw [STLC.shiftUp]
      simp
      split
      case isFalse => contradiction
      case isTrue =>
      simp
      exact Nat.add_sub_assoc hyp x
    contradiction
  case isFalse =>
    rw [STLC.shiftDown, STLC.shiftUp]
    simp_all
    split
    case isFalse => rfl
    case isTrue h1 h2 =>
      apply False.elim
      have := Trans.trans h1 h2
      simp_all

@[simp] theorem sameCutoffSub {n m : Nat} {hyp : n >= m} :
  (t ↑ (↑n) # c) ↓ m # c = t ↑ (↑(n - m)) # c := by
  cases t
  case lit => rfl
  case var x =>
    exact sameCutoffSubVar (hyp := hyp)
  case app fn arg =>
    rw [STLC.shiftUp, STLC.shiftDown, STLC.shiftUp]
    simp; exact ⟨sameCutoffSub (hyp := hyp), sameCutoffSub (hyp := hyp)⟩
  case abs T body =>
    rw [STLC.shiftUp, STLC.shiftDown, STLC.shiftUp]
    simp; exact sameCutoffSub (hyp := hyp)

lemma lowerCutoffVar (lower : c1 <= c2)  {n m : Nat} :
  ((STLC.var (base := base) x) ↑ n # c1) ↑ m # (c2 + n) =
  (((STLC.var x) ↑ m # c2) ↑ n # c1) := by
  repeat rw [STLC.shiftUp]
  split <;> split <;> repeat rw [STLC.shiftUp] <;> split <;> rw [STLC.shiftUp]
  <;> split <;> simp_all
  repeat linarith

theorem lowerCutoff (lower : c1 <= c2) {n m : Nat} :
  (t ↑ n # c1) ↑ m # (c2 + n) = ((t ↑ m # c2) ↑ n # c1) := by
  cases t
  case var x => exact lowerCutoffVar lower
  case app fn arg =>
    repeat rw [STLC.shiftUp]
    simp; exact ⟨lowerCutoff lower, lowerCutoff lower⟩
  case abs T t =>
    repeat rw [STLC.shiftUp]
    simp
    rw [Nat.add_right_comm c2 n 1]
    exact lowerCutoff (Nat.add_le_add_right lower 1)
  case lit => repeat rw [STLC.shiftUp]

lemma up.identityClosedH : UpperBound t i -> (t ↑ n # (c + i)) = t := by
  intro closedness
  cases t <;> rw [STLC.shiftUp]
  case var x =>
    simp
    intro h
    cases closedness
    linarith
  case abs => cases closedness; case abs b =>
    simp; exact identityClosedH b (c := c) (n := n)
  case app fn arg => cases closedness; case app b1 b2 =>
    simp; exact ⟨identityClosedH b1, identityClosedH b2⟩

theorem up.identityClosed : closed t -> t ↑ n # c = t := up.identityClosedH

lemma down.identityClosedH : UpperBound t i -> (t ↓ n # (c + i)) = t := by
  intro closedness
  cases t <;> rw [STLC.shiftDown]
  case var x =>
    simp
    intro h
    cases closedness
    linarith
  case abs => cases closedness; case abs b =>
    simp; exact identityClosedH b (c := c) (n := n)
  case app fn arg => cases closedness; case app b1 b2 =>
    simp; exact ⟨identityClosedH b1, identityClosedH b2⟩

theorem down.identityClosed : closed t -> t ↓ n # c = t := down.identityClosedH

end shift

/--
A lower bound on the variables occurring in a term above a certain cutoff.
Usually used to delineate between free and bound variables, and in
particular useful to say that a certain variable does not occur at all in
a term.
-/
inductive LowerBound : (term : STLC base) -> (idx cutoff : Nat) -> Prop :=
| bvar {below : n < cutoff} : LowerBound (STLC.var n) idx cutoff
| fvar {above : n > idx} : LowerBound (STLC.var n) idx cutoff
| lit : LowerBound (STLC.lit _) idx cutoff
| app : LowerBound fn idx cutoff ->
  LowerBound arg idx cutoff ->
  LowerBound (STLC.app fn arg) idx cutoff
| abs : LowerBound body (idx + 1) (cutoff + 1) ->
  LowerBound (STLC.abs T body) idx cutoff

namespace LowerBound

theorem occursIncrement {n : Nat} {hyp : n > 0} :
  LowerBound (arg ↑ n # cutoff) cutoff cutoff := by
  cases arg
  case lit => exact LowerBound.lit
  case app =>
    exact LowerBound.app (occursIncrement (hyp := hyp)) (occursIncrement (hyp := hyp))
  case var n =>
    cases n
    case zero =>
      rw [STLC.shiftUp]
      simp
      split
      case isTrue h =>
        exact LowerBound.fvar (above := by rw [h]; exact hyp)
      case isFalse h =>
        exact LowerBound.bvar (below := by exact Nat.zero_lt_of_ne_zero h)
    case succ nv =>
      rw [STLC.shiftUp]
      simp
      split
      case isTrue h =>
        apply LowerBound.fvar
        simp
        linarith
      case isFalse h =>
        apply LowerBound.bvar
        simp at h
        exact h
  case abs T a =>
    apply LowerBound.abs
    apply occursIncrement
    exact hyp

theorem cutoffStructure {n : Nat} :
  LowerBound t (cutoff + c) (cutoff + c) ->
  LowerBound (t ↑ n # c) (cutoff + n + c) (cutoff + n + c) := by
  intro h; cases t <;> rw [STLC.shiftUp]
  case lit => exact LowerBound.lit
  case app fn arg =>
    cases h
    apply LowerBound.app
    case a bf _ => exact LowerBound.cutoffStructure bf
    case a ba => exact LowerBound.cutoffStructure ba
  case var x =>
    simp
    cases h
    case bvar below =>
      split
      case isTrue =>
        apply LowerBound.bvar
        have : cutoff + n + c = cutoff + c + n := Nat.add_right_comm cutoff n c
        rw [this]
        simp
        exact below
      case isFalse h =>
        simp at h
        apply LowerBound.bvar
        rw [Nat.add_right_comm cutoff n c]
        exact Nat.lt_add_right n below
    case fvar above =>
      split
      case isTrue =>
        apply LowerBound.fvar
        simp
        rw [Nat.add_right_comm cutoff n c]
        simp
        exact above
      case isFalse h =>
        simp at h
        apply LowerBound.fvar
        simp_all
        linarith
  case abs body =>
    apply LowerBound.abs
    cases h
    case a.abs b =>
    have ih := LowerBound.cutoffStructure b (n := n) (c := c + 1)
    exact ih

lemma varNeq : ¬a = b -> LowerBound (STLC.var (base := base) a) b b := by
  intro h
  cases Nat.lt_or_gt_of_ne h
  case inl l => exact LowerBound.bvar (below := l)
  case inr g => exact LowerBound.fvar (above := g)

theorem substituteAt {n : Nat} :
  LowerBound t c c ->
  LowerBound ([(c + n) → t ↑ n] body) (c + n) (c + n) := by
  intro h
  cases body <;> rw [STLC.substituteAt]
  case lit => tauto
  case app =>
    apply LowerBound.app
    exact substituteAt h
    exact substituteAt h
  case abs T body =>
    apply LowerBound.abs
    have ih := substituteAt (n := n + 1) h (body := body)
    have : c + (n + 1) = c + n + 1 := by exact rfl
    repeat rw [this] at ih
    have : (t ↑ ↑(n + 1)) = ((t ↑ ↑n) ↑ 1) := by
      have sc := shift.sameCutoff (n := n) (m := 1) (c := 0) (t := t)
      exact sc.symm
    repeat rw [this] at ih
    exact ih
  case var n' =>
    split
    case isTrue => exact cutoffStructure h
    case isFalse h => exact varNeq h

end LowerBound

def notOccurs (term : STLC base) (idx : Nat) := LowerBound term idx idx

namespace notOccurs

theorem occursIncrement : notOccurs (arg ↑ 1) 0 := LowerBound.occursIncrement (hyp := by simp)

theorem substituteAt : notOccurs t 0 -> notOccurs ([0 → t] body) 0 := by
  intro h
  rw [notOccurs] at h
  have := LowerBound.substituteAt h (n := 0) (body := body)
  simp at this
  rw [notOccurs]
  exact this

end notOccurs

theorem UpperBound.notOccurs : UpperBound t i -> notOccurs t i := by
  intro h; induction h <;> tauto

namespace substituteAt
theorem notOccursTermIdentity : notOccurs t v -> ([v → a] t) = t := by
  intro noc
  induction t generalizing v a <;> rw [STLC.substituteAt]
  case var =>
    cases noc <;> simp_all
    case fvar | bvar => intro h; apply False.elim; linarith
  case abs T body ih => simp; cases noc; case abs b =>
    exact ih (v := v + 1) (a := a ↑ 1) b
  case app fn arg ih1 ih2 => simp; cases noc; case app fnb argb =>
    exact ⟨ih1 fnb, ih2 argb⟩

theorem upperBoundTermIdentity : UpperBound t v -> ([v → a] t) = t := by
  intro b; exact (b.notOccurs |> notOccursTermIdentity)

theorem closedTermIdentity : closed t -> ([v → a] t) = t := by
  intro closedness; exact (closedness.trans (by simp) |> upperBoundTermIdentity)
end substituteAt

namespace substitution

theorem lit : {i → a} (STLC.lit l) = STLC.lit l := by
  rw [STLC.substitutionAt, STLC.substituteAt, STLC.shiftDown]

theorem abs : {i → a} (STLC.abs T body) = STLC.abs T ({(i + 1) → a} body) := by
  rw [STLC.substitutionAt, STLC.substituteAt, STLC.shiftDown]
  rw [STLC.substitutionAt]
  simp

theorem app : {i → a} (fn @ arg) = ({i → a} fn) @ ({i → a} arg) := by
  rw [STLC.substitutionAt, STLC.substituteAt, STLC.shiftDown,
    ← STLC.substitutionAt, ← STLC.substitutionAt]

theorem varAbove : {i → t} (STLC.var (i + n + 1)) = STLC.var (i + n) := by
  rw [STLC.substitutionAt, STLC.substituteAt]; split
  case isTrue => apply False.elim; linarith
  case isFalse => rw [STLC.shiftDown]; simp; linarith

theorem varBelow : {(i + n + 1) → t} (STLC.var i) = STLC.var i := by
  rw [STLC.substitutionAt, STLC.substituteAt]; split
  case isTrue => apply False.elim; linarith
  case isFalse => rw [STLC.shiftDown]; simp

theorem varBelowLtHyp : n < i -> {i → t} (STLC.var n) = STLC.var n := by
  intro lt
  have ⟨m, pf⟩ := Nat.exists_eq_add_of_lt lt
  subst pf
  exact varBelow

theorem varAboveGtHyp : (n + 1) > i -> {i → t} (STLC.var (n + 1)) = STLC.var n := by
  intro gt
  have ⟨m, pf⟩ := Nat.exists_eq_add_of_lt gt
  simp at pf
  repeat rw [pf]
  exact varAbove

theorem closedVarIdentity : closed t -> ({v → t} STLC.var v) = t := by
  intro closedness
  rw [STLC.substitutionAt, STLC.substituteAt]
  simp
  cases t <;> rw [STLC.shiftUp]
  case lit => rw [STLC.shiftDown]
  case var => contradiction
  case abs body => cases closedness; case abs b =>
    rw [STLC.shiftDown]; simp_all
    rw [shift.up.identityClosedH b, shift.down.identityClosedH b]
  case app fn arg => cases closedness; case app b1 b2 =>
    rw [STLC.shiftDown]
    simp; repeat rw [shift.up.identityClosed, shift.down.identityClosed]
    constructor; repeat tauto

theorem upperBoundTermIdentity : UpperBound t v -> ({v → a} t) = t := by
  intro b
  rw [STLC.substitutionAt]
  rw [substituteAt.upperBoundTermIdentity $ b]
  have := shift.down.identityClosedH b (c := 0) (n := 1)
  simp at this
  exact this

theorem closedTermIdentity : closed t -> ({v → a} t) = t := by
  intro closedness; exact upperBoundTermIdentity (closedness.trans (by simp))

theorem zeroIdentity : ({0 → t} STLC.var 0) = t := by
  rw [STLC.substitutionAt, STLC.substituteAt]; simp

end substitution

lemma List.getSomeLength {Γ : List α} : Γ[n]? = some T -> n < Γ.length := by
  intro h
  cases n <;> cases Γ <;> try tauto
  case zero.cons hd tl => simp_all
  case succ.cons n hd tl =>
    simp_all
    exact getSomeLength h

theorem HasType.closedH : (Γ ⊢ t : T) -> UpperBound t Γ.length := by
  intro h
  cases h <;> try tauto
  case var n lh =>
    apply UpperBound.var
    exact List.getSomeLength lh
  case abs body _ adj =>
    apply UpperBound.abs
    exact closedH adj
  case app argj fnj =>
    apply UpperBound.app
    exact closedH fnj
    exact closedH argj

theorem HasType.closed : ([] ⊢ t : T) -> closed t := closedH
