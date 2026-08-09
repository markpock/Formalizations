import Mathlib.Tactic
import Mathlib.Data.Finset.Basic
import Batteries

set_option linter.flexible false

def ident := String
def stringeq : String -> String -> Bool := λ a b => a == b
instance : BEq ident where beq := stringeq

def store := ident -> ℕ
def store.update : store -> ident -> ℕ -> store :=
  fun s i n x => if i == x then n else s x

structure heap :=
  find : ℕ -> Option ℕ
  finite : ∃ i : ℕ, ∀ j ≥ i, find j = none

def heap.disjoint (h : heap) (h' : heap) : Prop :=
  ¬ ∃ x v v', h.find x = some v ∧ h'.find x = some v'
infix:50 " ∥ " => heap.disjoint
theorem heap.disjoint.comm {h h' : heap} : (h ∥ h') = (h' ∥ h) := by
  apply propext; constructor; case a.mp | a.mpr =>
  intro hyp ⟨x, v, v', h1, h2⟩
  exact hyp ⟨x, v', v, h2, h1⟩

theorem heap.ext : ∀ h h' : heap, (∀ i, h.find i = h'.find i) -> h = h' := by
  intro ⟨f1, fin1⟩ ⟨f2, fin2⟩ hyp
  simp_all; funext x; exact hyp x

def heap.union (h : heap) (h' : heap) : heap := ⟨
  fun addr => h.find addr <|> h'.find addr, by
  let ⟨hi, pfh⟩ := h.finite
  let ⟨h'i, pfh'⟩ := h'.finite
  exists max hi h'i
  intro j hyp
  simp_all
⟩

instance : Union heap where union := heap.union
@[simp] theorem heap.union.rewrite {h h' : heap} : h ∪ h' = h.union h' := by
  rw [Union.union, instUnionHeap]
theorem heap.union.comm {h h' : heap} : h ∥ h' -> h ∪ h' = h' ∪ h := by
  intro disj; simp; rw [union, union]; simp; funext addr
  cases eq : (h.find addr) <;> cases eq' : (h'.find addr) <;> try simp
  case some.some val1 val2 => exact disj ⟨addr, val1, val2, eq, eq'⟩ |> False.elim

inductive Aexp :=
  | const (_ : ℕ)
  | read (_ : ident)
  | plus (_ _ : Aexp)
  | minus (_ _ : Aexp)
  | mult (_ _ : Aexp)

def Aexp.eval : Aexp -> store -> ℕ :=
  fun a s => match a with
  | const n => n
  | read x => s x
  | plus a b => a.eval s + b.eval s
  | minus a b => a.eval s - b.eval s
  | mult a b => a.eval s * b.eval s

inductive Bexp :=
  | verum
  | falsum
  | and (_ _ : Bexp)
  | not (_ : Bexp)
  | eq (_ _ : Aexp)

def Bexp.eval : Bexp -> store -> Bool :=
  fun b s => match b with
  | verum => true
  | falsum => false
  | and p q => p.eval s && q.eval s
  | not p => !p.eval s
  | eq p q => p.eval s == q.eval s

def heap.lowerBound (h : heap) (i : ℕ) : Prop :=
  (∀ j ≥ i, h.find j = none) ∧ ∀ addr : ℕ, (∀ j ≥ addr, h.find j = none) -> i ≤ addr

theorem heap.lowerBound.unique {h : heap} :
  h.lowerBound i -> h.lowerBound j -> i = j := by
  intro h1 h2
  rw [lowerBound] at *
  by_contra c
  have := min_lt_max.mpr c
  have t1 : ∀ (addr : ℕ), (∀ j ≥ addr, h.find j = none) -> max i j ≤ addr := by
    intro a1 a2
    cases max_choice i j
    case inl ha =>
      rw [ha] at *
      exact h1.right a1 a2
    case inr ha =>
      rw [ha] at *
      exact h2.right a1 a2
  have : ∀ a ≥ min i j, h.find a = none := by
    intro a1 a2
    have : i ≤ a1 ∨ j ≤ a1 := inf_le_iff.mp a2
    cases this
    case inl h => exact h1.left a1 h
    case inr h => exact h2.left a1 h
  have := t1 (min i j) this
  linarith

def heap.update (h : heap) (addr v : ℕ) : heap := ⟨
  fun x => if x = addr then v else h.find x, by
  let ⟨b, fin⟩ := h.finite
  exists (max b (addr + 1))
  intro j hyp
  simp_all
  exact Nat.ne_of_lt' hyp.right
⟩

def heap.alloc (h : heap) (addr amt : ℕ) : heap :=
  match amt with
  | 0 => h
  | n + 1 => (h.update addr 0).alloc (addr + 1) n

def heap.free (h : heap) (addr : ℕ) : heap := ⟨
  fun x => if x = addr then none else h.find x, by
  let ⟨b, fin⟩ := h.finite; exists b; simp_all
⟩

inductive Imp :=
  | skip
  | assign (s : ident) (v : Aexp)
  | ite (b : Bexp) (c1 c2 : Imp)
  | while (b : Bexp) (c : Imp)
  | seq (c1 c2 : Imp)
  | alloc (s : ident) (amt : Aexp)
  | get (s : ident) (addr : Aexp)
  | set (addr : Aexp) (val : Aexp)
  | free (addr : Aexp)

inductive SmallStep : Imp × store × heap -> Imp × store × heap -> Prop :=
  | assign : SmallStep (.assign x v, s, h) (.skip, s.update x (v.eval s), h)
  | ite : SmallStep (.ite b c1 c2, s, h) (if b.eval s then c1 else c2, s, h)
  | while : SmallStep (.while b c, s, h) (if b.eval s then .while b c else .skip, s, h)
  | seqSkip : SmallStep (.seq .skip c2, s, h) (c2, s, h)
  | seqStep : SmallStep (c1, s, h) (c1', s', h') ->
    SmallStep (.seq c1 c2, s, h) (.seq c1' c2, s', h')
  | alloc {amt} : h.lowerBound j ->
    SmallStep (.alloc x amt, s, h) (.skip, s.update x j, h.alloc j (amt.eval s))
  | get {addr} : h.find (addr.eval s) = some v ->
    SmallStep (.get x addr, s, h) (.skip, s.update x v, h)
  | set {addr} : h.find (addr.eval s) ≠ none ->
    SmallStep (.set addr v, s, h) (.skip, s, h.update (addr.eval s) (v.eval s))
  | free {addr} : h.find (addr.eval s) = some v ->
    SmallStep (.free addr, s, h) (.skip, s, h.free (addr.eval s))
infixr:70 " ==> "  => SmallStep

theorem SmallStep.deterministic : e ==> e1 -> e ==> e2 -> e1 = e2 := by
  intro red1 red2
  induction red1 <;> try cases red2; simp_all; done
  case seqSkip =>
    cases red2
    case seqSkip => simp_all
    case seqStep a => cases a
  case seqStep c1 s1 h2 c' s' h' c2 r1 ih =>
    cases red2
    case seqSkip => cases r1
    case seqStep c3 s3 h3 r2 => simp_all; have := deterministic r1 r2; simp_all
  case alloc x s h j amt a =>
    cases red2; case alloc j' b =>
    simp_all; have : j = j' := heap.lowerBound.unique a b
    subst this; simp

def assertion := store -> heap -> Prop

def trueA : assertion := fun _ _ => True
def falseA : assertion := fun _ _ => False
def emptyA : assertion := fun _ h => ∀ x : ℕ, h.find x = none
def singletonA (x : ℕ) (v : ℕ) : assertion :=
  fun _ h => h.find x = v
def separatingConjunctionA (p q : assertion) : assertion :=
  fun s h => ∃ h1 h2, h = h1 ∪ h2 ∧ h1 ∥ h2 ∧ p s h1 ∧ q s h2
def separatingImplicationA (p q : assertion) : assertion :=
  fun s h => ∀ h' : heap, h ∥ h' -> p s h' -> q s (h ∪ h')

instance : Top assertion where top := trueA
instance : Bot assertion where bot := falseA
instance : Mul assertion where mul := separatingConjunctionA
@[simp] theorem separatingConjunctionA.rewrite : p * q = separatingConjunctionA p q := by
  rw [HMul.hMul, instHMul]; simp; rw [Mul.mul, instMulAssertion]

instance : EmptyCollection assertion where emptyCollection := emptyA
@[simp] theorem emptyA.rewrite : (∅:assertion) = emptyA := by
  rw [EmptyCollection.emptyCollection, instEmptyCollectionAssertion]

def heap.empty : heap := ⟨fun _ => none, by simp⟩
instance : EmptyCollection heap where emptyCollection := heap.empty
@[simp] theorem heap.empty.rewrite : (∅:heap) = heap.empty := by
  rw [EmptyCollection.emptyCollection, instEmptyCollectionHeap]

theorem heap.empty.disjoint : ∀ h : heap, h ∥ ∅ := by
  intro h; rw [heap.disjoint]
  intro ⟨x, _, v', _, contra⟩
  simp at contra
  rw [heap.empty] at contra
  simp at contra

infixr:80 " -* "  => separatingImplicationA
infixr:90 " ↦ "   => singletonA

lemma heap.union.emptyNeutral {h : heap} : h ∪ ∅ = h := by
  simp; rw [union]; apply heap.ext; intro i; simp
  unfold Option.or; split
  case h_1 => symm; assumption
  case h_2 => rw [empty]; simp; symm; assumption

theorem separatingConjunction.associative {p q : assertion} : (p * q) = (q * p) := by
  funext s h
  simp_all; constructor
  case mp =>
    intro ⟨h1, h2, complete, disj, pholds, qholds⟩
    unfold separatingConjunctionA
    exact ⟨h2, h1, heap.union.comm disj ▸ complete, heap.disjoint.comm ▸ disj, qholds, pholds⟩
  case mpr =>
    intro ⟨h1, h2, complete, disj, pholds, qholds⟩
    unfold separatingConjunctionA
    exact ⟨h2, h1, heap.union.comm disj ▸ complete, heap.disjoint.comm ▸ disj, qholds, pholds⟩

theorem emptyA.toEmpty : emptyA s h -> h = ∅ := by
  intro h
  simp_all
  rw [emptyA] at h
  rw [heap.empty]
  apply heap.ext
  intro i
  simp
  exact h i

theorem emptyA.ofEmpty : emptyA s ∅ := by simp; rw [emptyA, heap.empty]; simp

theorem emptyA.neutral {p : assertion} : (p * ∅) = p := by
  funext s h
  simp; constructor
  case mp =>
    intro hyp
    unfold separatingConjunctionA at hyp
    let ⟨h1, h2, eq, _, pred, disu⟩ := hyp
    have := disu.toEmpty
    subst this
    rw [heap.union.emptyNeutral (h := h1)] at eq
    subst eq
    exact pred
  case mpr =>
    intro hyp
    unfold separatingConjunctionA
    exists h, ∅
    constructor; symm
    apply heap.union.emptyNeutral
    constructor
    apply heap.empty.disjoint
    constructor
    exact hyp
    exact emptyA.ofEmpty

inductive RTC (rel : α -> α -> Prop) : α -> α -> Prop :=
  | rfl : RTC rel a a
  | step : RTC rel a b -> rel b c -> RTC rel b c

def stuck (rel : α -> α -> Prop) (init : α) : Prop :=
  ∃ s, RTC rel init s ∧ ¬∃ s', rel s s'

/--
This isn't horrible, but the problem is that {|P|} c {|Q|} doesn't
guarantee {|P * R|} c {|Q * R|} under this. One nice thing -- the
command is guaranteed to step.
-/
def assertion.holdsAfter (p : assertion) (c : Imp) (q : assertion) : Prop :=
  ∀ s h, p s h -> ∃ c' s' h', c = .skip ∨ (c, s, h) ==> (c', s', h') ∧ q s' h'

inductive Modifies : Imp -> ident -> Prop :=
  | assign : Modifies (.assign x _) x
  | iteLeft : Modifies c1 x -> Modifies (.ite _ c1 c2) x
  | iteRight : Modifies c2 x -> Modifies (.ite _ c1 c2) x
  | while : Modifies c x -> Modifies (.while _ c) x
  | seqLeft : Modifies c1 x -> Modifies (.seq c1 c2) x
  | seqRight : Modifies c2 x -> Modifies (.seq c1 c2) x
  | alloc : Modifies (.alloc x _) x
  | get : Modifies (.get x _) x

def IndependentOf (a : assertion) (vars : ident -> Prop) : Prop :=
  -- Any stores that are the same up to vars will have the same result
  -- on the same assertion with the same heap.
  ∀ s1 s2 : store, ∀ h : heap,
  (∀ x : ident, (¬ vars x -> s1 x = s2 x)) -> a s1 h = a s2 h

/--
Idea is to *not ensure termination in general* but to ensure freedom
from memory faults. This means that the command steps.
-/
def assertion.triple (p : assertion) (c : Imp) (q : assertion) : Prop :=
  ∀ r : assertion, IndependentOf r (Modifies c) -> (p * r).holdsAfter c (q * r)

notation "{" "{|" P : 10 "|}" S : 10 "{|" Q : 1 "|}" "}" => assertion.triple P S Q
notation "{" "⦃" P : 10 "⦄" S : 10 "⦃" Q : 1 "⦄" "}" => assertion.triple P S Q

#check {  {| ⊤ |} .skip {| ⊤ |}  }
#check {  ⦃⊤⦄ .skip ⦃⊤⦄  }

example : { {| ⊤ |} .skip {| ⊤ |}  } := by
  rw [assertion.triple]
  intro r _
  rw [assertion.holdsAfter]
  intro s h _
  simp
  tauto

def pureAssertion := store -> Prop
def pureConj : pureAssertion -> assertion -> assertion := fun pa a s h => pa s ∧ a s h
infixr:35 " //\\\\ "   => pureConj
def Aexp.equals : Aexp -> ℕ -> pureAssertion := fun a n s => a.eval s = n

theorem heap.disjoint.updatePreserves : h.find a ≠ none -> h ∥ h' -> h.update a v ∥ h' := by
  intro indomain disj; rw [disjoint] at *;
  intro ⟨x, v, v', falso⟩; rw [heap.update] at falso
  simp at falso; simp at disj; split at falso; simp at indomain
  have ⟨g, pf⟩ := Option.ne_none_iff_exists'.mp indomain
  case isTrue valn eq => have := disj a g pf v'; subst eq; tauto
  case isFalse => tauto

class Eval (α : Type u) (β : outParam (Type v)) where
  eval : α → β
notation "⟦" a "⟧" => Eval.eval a

class EvalUnder (α : Type u) (σ : Type w) (β : outParam (Type v)) where
  evalUnder : α → σ → β
notation "⟦" a " | " s "⟧" => EvalUnder.evalUnder a s

instance : Eval Aexp (store -> ℕ) where eval := Aexp.eval
instance : EvalUnder Aexp store ℕ where evalUnder := Aexp.eval

-- *p = p
def seplogproof {e : Aexp} : {
  {| (⟦e | ·⟧ = n) //\\ n ↦ 3 |}
  .set e e
  {| (⟦e | ·⟧ = n) //\\ n ↦ n |}
} := by
  rw [assertion.triple]; intro r _; rw [assertion.holdsAfter]
  intro s h _; simp; exists .skip, s, h.update n n
  rename_i arg; cases arg; case intro w hn =>
  let ⟨h2, pf1, pf2, ⟨left', right'⟩, right⟩ := hn
  have n1 : w.find (e.eval s) ≠ none := by
    rw [singletonA] at right'; rw [EvalUnder.evalUnder, instEvalUnderAexpStoreNat] at left'; simp at left'
    rw [left']; intro h; rw [h] at right'; contradiction
  have n2 : h.find (e.eval s) ≠ none := by
    rw [pf1]; simp; rw [heap.union]; simp
    intro a; contradiction
  rw [EvalUnder.evalUnder, instEvalUnderAexpStoreNat] at left'; simp at left'; subst left';
  constructor
  · apply SmallStep.set; assumption
  · unfold separatingConjunctionA
    exists w.update (e.eval s) (e.eval s), h2; constructor
    case left =>
      rw [pf1]
      unfold heap.update; simp
      unfold heap.union; simp
      funext i; split <;> simp
    case right => rw [pureConj]; exact ⟨
      heap.disjoint.updatePreserves n1 pf2,
      ⟨by rw [EvalUnder.evalUnder, instEvalUnderAexpStoreNat], by rw [singletonA, heap.update]; simp⟩,
      by assumption
    ⟩
