import Formalizations.STLC.Basic
import Formalizations.STLC.Lemmas
import Formalizations.STLC.Preservation
import Mathlib.Tactic

set_option relaxedAutoImplicit true

/-
Development of substitution for multiple variables simultaneously.
Necessary for defining normalization.
-/

def pairwise (l₁ : List α) (l₂ : List β) (p : α -> β -> Prop) : Prop :=
  l₁.length = l₂.length ∧
  ∀ i : Nat, ∀ a : α, l₁[i]? = some a -> ∃ b : β, l₂[i]? = some b ∧ p a b

namespace pairwise

theorem app : pairwise l1 l2 p -> {i : Nat} -> l1[i]? = some a ->
  ∃ b, l2[i]? = some b ∧ p a b := by
  intro pr i l1a
  rw [pairwise] at pr
  have ⟨_, fn⟩ := pr
  exact fn i a l1a

theorem weaken : (pairwise l1 l2 p) -> (∀ a, ∀ b, p a b -> q a b) -> (pairwise l1 l2 q) := by
  repeat rw [pairwise]
  intro pr fn
  constructor
  case left =>
    exact pr.left
  case right =>
    intro i a h
    have ⟨b, lh, pb⟩ := pr.right i a h
    exact ⟨b, lh, fn a b pb⟩

theorem empty : pairwise [] [] p := by
  rw [pairwise]
  constructor
  tauto
  simp_all

theorem emptyEqL : pairwise Γ [] p -> Γ = [] := by
  rw [pairwise]
  intro ⟨h, _⟩
  simp at h
  cases Γ
  case nil => rfl
  case cons => contradiction

theorem emptyEqR : pairwise [] Γ p -> Γ = [] := by
  rw [pairwise]
  intro ⟨h, _⟩
  simp at h
  cases Γ
  case nil => rfl
  case cons => contradiction

def tl : pairwise (a::as) (b::bs) p -> pairwise as bs p := by
  repeat rw [pairwise]
  intro ⟨l, fn⟩
  constructor
  case left => simp_all
  case right =>
    intro i a _
    have := fn (i + 1) a (by simp_all)
    simp_all

def hd : pairwise (a::as) (b::bs) p -> p a b := by
  intro h
  rw [pairwise] at h
  let ⟨_, fn⟩ := h
  let ⟨hm, pf1, predsa⟩ := fn 0 a (by simp)
  simp_all

def cons : pairwise as bs p -> p a b -> pairwise (a::as) (b::bs) p := by
  intro pr rel
  rw [pairwise]
  constructor
  case left => simp; exact pr.left
  case right =>
    intro i a' lh; cases i
    case zero => simp_all
    case succ i => simp_all; exact pr.app lh

theorem weakenLeft {q : α -> Prop} : pairwise as bs p ->
  (∀ a, ∀ b, p a b -> q a) -> ∀ a ∈ as, q a := by
  intro pr fn a mem
  have ⟨i, pf⟩ := List.getElem?_of_mem mem
  have ⟨b, _, psat⟩ := pr.app pf
  exact fn a b psat

lemma genLeftHyp {as : List α} {bs : List β} {i : Nat} :
  as.length = bs.length -> bs[i]? = some b -> ∃ a, as[i]? = some a := by
  intro len bsome
  cases bs
  case nil => contradiction
  case cons hdb tlb =>
    cases as
    case nil => contradiction
    case cons hda tlb =>
    cases i
    case zero => simp
    case succ n =>
      simp_all
      exact genLeftHyp len bsome

theorem weakenRight {q : β -> Prop} : pairwise as bs p ->
  (∀ a, ∀ b, p a b -> q b) -> ∀ b ∈ bs, q b := by
  intro pr fn b mem
  have ⟨i, pf⟩ := List.getElem?_of_mem mem
  have ⟨a, apf⟩ := genLeftHyp pr.left pf
  have ⟨b', les, psat⟩ := pr.app apf
  have : b = b' := by simp_all
  subst this
  exact fn a b psat

end pairwise

def substituteListAt (body : STLC base) (i : Nat) (subargs : List (STLC base)) : STLC base :=
  match subargs with
  | [] => body
  | subarg::subargs' => substituteListAt ({i → subarg} body) i subargs'

def substituteList {base : Type} := (substituteListAt (base := base) · 0 ·)

namespace substituteList

theorem closedTermIdentity : closed t -> substituteList t Γ = t := by
  intro closedness
  induction Γ
  case nil => tauto
  case cons hd tl ih =>
    rw [substituteList, substituteListAt,
      substitution.closedTermIdentity closedness, ← substituteList]
    exact ih

theorem lit : substituteListAt (STLC.lit l) i Γ = (STLC.lit l) := by
  induction Γ
  tauto
  tauto

theorem var : Γ[x]? = some t -> _root_.closed t -> substituteList (STLC.var x) Γ = t := by
  cases Γ
  case nil => tauto
  case cons hd tl =>
    intro lh closedness
    rw [substituteList, substituteListAt, STLC.substitutionAt, STLC.substituteAt]
    cases x
    case zero => simp_all; rw [← substituteList, closedTermIdentity closedness]
    case succ n =>
      simp_all; rw [STLC.shiftDown]; simp
      exact var lh closedness

lemma empty : substituteListAt t i [] = t := by cases t <;> rw [substituteListAt]

lemma app :
  substituteListAt (STLC.app fn arg) i Γ =
  STLC.app (substituteListAt fn i Γ) (substituteListAt arg i Γ) := by
  cases Γ <;> rw [substituteListAt]
  tauto
  case cons hd tl =>
    rw [substituteListAt, STLC.substitutionAt, STLC.substituteAt, STLC.shiftDown]
    exact app

lemma abs :
  substituteListAt (STLC.abs T body) i Γ = STLC.abs T (substituteListAt body (i + 1) Γ) := by
  cases Γ
  case nil => rw [substituteListAt]; simp; rw [substituteListAt]
  case cons hd tl =>
    rw [substituteListAt, substituteListAt, substitution.abs]
    exact abs (body := {(i + 1) → hd} body)

theorem preserves :
  (Γ ⊢ t : T) -> pairwise Γ vs (fun Tt t => [] ⊢ t : Tt) ->
  ([] ⊢ substituteList t vs : T) := by
  intro j pr
  cases vs
  case nil =>
    have := pr.emptyEqL
    subst this
    rw [substituteList, substituteListAt]
    exact j
  case cons hd tl =>
    rw [substituteList, substituteListAt]
    cases Γ
    case nil =>
      have := pr.emptyEqR
      contradiction
    case cons Thd Ttl =>
      have := substitution.preserves j (arg := hd) (weakening pr.hd)
      exact preserves this pr.tl

end substituteList
