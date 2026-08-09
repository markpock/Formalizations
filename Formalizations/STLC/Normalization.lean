import Formalizations.STLC.Basic
import Formalizations.STLC.Lemmas
import Formalizations.STLC.Preservation
import Formalizations.STLC.MultipleSubstitution
import Mathlib.Tactic

set_option relaxedAutoImplicit true
set_option linter.style.emptyLine false
set_option linter.style.dollarSyntax false
set_option linter.flexible false

inductive NF : STLC base -> Prop :=
| lit : NF (.lit _)
| var : NF (.var _)
| abs : NF (.abs _ _)

namespace NF

theorem value : NF t -> ([] ⊢ t : T) -> value t := by
  intro j nf; cases j <;> cases nf <;> tauto

theorem closedAbs {t : STLC base} :
  NF t -> ([] ⊢ t : (STLCT.arrow T T')) -> ∃ body : STLC base, t = STLC.abs T body := by
  intro j nf
  cases nf <;> cases j
  · contradiction
  · simp

theorem notStep : NF t -> ¬ ∃ t', t ==> t' := by
  intro nf ⟨t', s⟩; cases nf <;> cases s
end NF

def halts (t : STLC base) : Prop :=
  ∃ t' : STLC base, t ==>* t' ∧ NF t'

namespace halts

lemma abs : halts (STLC.abs T body) := by
  rw [halts]
  exact ⟨STLC.abs T body, by tauto, by tauto⟩

lemma liftStep (step : t ==> t') : ([] ⊢ t : T) -> (halts t' <-> halts t) := by
  intro j1
  constructor
  case mp =>
    intro ⟨fin, ch, nf⟩
    exact ⟨fin, ch.cons step, nf⟩
  case mpr =>
    intro ⟨fin, ch, nf⟩
    have := Evaluates.tl j1 step (t'' := fin) ch (by
      intro h; subst h; have := nf.notStep
      exact this ⟨t', step⟩
    )
    exact ⟨fin, this, nf⟩

end halts

def SN (t : STLC base) (T : STLCT) (_j : [] ⊢ t : T) : Prop :=
  match T with
  | .atom => halts t
  | .arrow T1 T2 => halts t ∧
    (∀ (s : STLC base), (js : [] ⊢ s : T1) ->
      SN (_j := js) (t := s) (T := T1) ->
      SN (t := .app t s) (T := T2) (_j := by tauto))

namespace SN

def lit : SN (STLC.lit l) (STLCT.atom) (HasType.lit) := by
  rw [SN]
  rw [_root_.halts]
  exact ⟨STLC.lit l, by tauto, by tauto⟩

lemma subst : x = y -> (SN x T j <-> SN y T j') := by
  intro eq; constructor <;> (intro sn; subst eq; exact sn)

lemma subst' (x : STLC base) (eq : x = y) (j : ([] ⊢ x : T)) (sn : SN x T j) : SN y T j' := by
  subst eq; exact sn

lemma liftStep.mp (step : t ==> t') : SN t' T j' -> SN t T j := by
  cases T
  case atom =>
    rw [SN, SN]
    intro h
    exact (halts.liftStep step j).mp h
  case arrow =>
    rw [SN, SN]
    intro ⟨halt, preservesSN⟩
    constructor
    case left =>
      exact (halts.liftStep step j).mp halt
    case right TA TR =>
      intro s js SNs
      have SNt'apps := preservesSN s js SNs
      have : (t @ s) ==> (t' @ s) := by tauto
      exact mp this SNt'apps

lemma liftStep.mpr (step : t ==> t') : SN t T j -> SN t' T j' := by
  cases T
  case atom =>
    rw [SN, SN]
    intro h
    exact (halts.liftStep step j).mpr h
  case arrow =>
    rw [SN, SN]
    intro ⟨halt, preservesSN⟩
    constructor
    case left =>
      exact (halts.liftStep step j).mpr halt
    case right =>
      intro s js SNs
      have SNtapps := preservesSN s js SNs
      have : (t @ s) ==> (t' @ s) := by tauto
      exact mpr this SNtapps

lemma liftStep (step : t ==> t') : SN t' T j' <-> SN t T j := by
  constructor
  case mp => exact liftStep.mp step
  case mpr => exact liftStep.mpr step

lemma liftRTC.mp (rtc : t ==>* t') : SN t' T j' -> SN t T j := by
  intro sn
  induction rtc
  tauto
  case cons step _ ih =>
    have snt2 := ih (j' := j') (j := step.preserves j) sn
    exact (liftStep step (j := j)).mp snt2

lemma liftRTC.mpr (rtc : t ==>* t') : SN t T j -> SN t' T j' := by
  intro sn; induction rtc; tauto; case cons step _ ih =>
    have := (liftStep step (j := j) (j' := step.preserves j)).mpr sn
    exact ih (j := step.preserves j) (j' := j') this

lemma liftRTC (rtc : t ==>* t') : SN t' T j' <-> SN t T j := by
  constructor
  case mp => exact liftRTC.mp rtc
  case mpr => exact liftRTC.mpr rtc

def halts (sn : SN t T j) : halts t := by
  cases T <;> rw [SN] at sn
  case atom => exact sn
  case arrow sn => exact sn.1

end SN

theorem substitution.commClosedH {hd s' body : STLC base} :
  closed hd -> closed s' ->
  {i → hd} {i → s'} body = {i → s'} {(i + 1) → hd} body := by
  intro vh vs
  induction body generalizing i
  case lit => repeat rw [substitution.lit]
  case var n =>
    have quadrichotomy : n = i ∨ n = i + 1 ∨ n < i ∨ n > i + 1 := by
      have : n = i ∨ n < i ∨ n > i := by simp_all; exact eq_or_ne n i
      have : n > i -> n = i + 1 ∨ n > i + 1 := by
        intro h
        exact Or.symm (Decidable.lt_or_eq_of_le' h)
      tauto
    cases quadrichotomy
    case inl eq_i =>
      have ub : UpperBound (STLC.var (base := base) n) (n + 1) := by tauto
      subst eq_i; rw [substitution.closedVarIdentity vs, substitution.closedTermIdentity vs,
        substitution.upperBoundTermIdentity ub, substitution.closedVarIdentity vs]
    case inr neq =>
    cases neq
    case inl eq_i_plus_1 =>
      have := substitution.varAbove (t := s') (n := 0) (i := i)
      subst eq_i_plus_1; simp_all; rw [substitution.closedVarIdentity vh,
        substitution.closedVarIdentity vh, substitution.closedTermIdentity vh]
    case inr neq =>
    cases neq
    case inl lt =>
      rw [substitution.varBelowLtHyp (Nat.lt_add_right 1 lt)]
      repeat rw [substitution.varBelowLtHyp lt]
    case inr gt =>
      cases n; case zero => contradiction
      case succ n =>
      simp at gt; rw [substitution.varAboveGtHyp (Nat.lt_add_right 1 gt),
        substitution.varAboveGtHyp (Nat.add_lt_add_right gt 1)]
      cases n; case zero => contradiction
      case succ n => repeat rw [substitution.varAboveGtHyp gt]
  case abs =>
    repeat rw [substitution.abs]
    simp; tauto
  case app =>
    repeat rw [substitution.app]
    simp; tauto

theorem substitution.commClosed {hd s' body : STLC base} :
  closed hd -> closed s' -> {0 → hd} {0 → s'} body = {0 → s'} {1 → hd} body := commClosedH

lemma substituteList.comm :
  closed s' -> (∀ v ∈ vs, closed v) ->
  {0 → s'} substituteListAt body 1 vs = substituteList body (s' :: vs) := by
  intro closed_s' closed_vs
  rw [substituteList, substituteListAt]
  induction vs generalizing body
  case nil =>
    repeat rw [substituteListAt]
  case cons hd tl ih =>
    rw [substituteListAt, substituteListAt]
    have := ih (body := {1 → hd} body) (by simp_all)
    rw [this, substitution.commClosed]
    · simp_all
    · exact closed_s'

lemma substituteList.reduceRedex :
  (∀ v ∈ vs, closed v) ->
  ([] ⊢ (STLC.abs TA (substituteListAt body 1 vs)) @ s' : TR) -> value s' ->
  ((STLC.abs TA (substituteListAt body 1 vs)) @ s') ==> substituteList body (s'::vs) := by
  intro closedvs tj val
  cases tj; case app argj fnj => cases fnj; case abs augj =>
  have stepr := Reduces.eAppAbs (T := TA) (body := (substituteListAt body 1 vs)) (val := val)
  have := comm argj.closed closedvs (body := body)
  rw [← this]
  exact stepr

theorem strongNormalizationH
  {t : STLC base} {T : STLCT}
  {vs : List (STLC base)} (j : Γ ⊢ t : T) (values : ∀ v ∈ vs, value v)
  (substit : pairwise Γ vs (fun T t => ∃ jt : ([] ⊢ t : T), SN t T jt)) :
  SN (substituteList t vs) T
    (substituteList.preserves (vs := vs) j (substit.weaken (by tauto))) := by
  induction j generalizing vs
  case lit l => exact (SN.subst (substituteList.lit (Γ := vs) (l := l))).mpr SN.lit
  case var x _ lh =>
    have ⟨v, isSome, vj, SNv⟩ := substit.app lh
    exact (SN.subst (substituteList.var (Γ := vs) (x := x) isSome vj.closed)).mpr SNv
  case abs TA l body TR appendj ih =>
    rw [SN]; constructor
    case left => rw [substituteList, substituteList.abs]; exact halts.abs
    case right =>
      intro s js SNs

      let ⟨s', rtcs', nf⟩ := SNs.halts
      have js' := rtcs'.preserves js
      have values' : value s' := nf.value js'
      have SNs' := (SN.liftRTC (j := js) (j' := js') rtcs').mpr SNs

      have jsubs : [] ⊢ (substituteList (STLC.abs TA body) vs) @ s : TR := HasType.app
        (substituteList.preserves (Γ := l) (HasType.abs appendj) (substit.weaken (by tauto))) js

      have jsubs' : [] ⊢ (STLC.abs TA (substituteListAt body 1 vs)) @ s' : TR :=
        substituteList.abs ▸ (HasType.app (
          substituteList.preserves (HasType.abs appendj) (substit.weaken (by tauto))
        ) (rtcs'.preserves js))

      have SNs1 : SN ((STLC.abs TA (substituteListAt body 1 vs)) @ s') TR jsubs' := by
        apply (SN.liftStep $ substituteList.reduceRedex
          (substit.weakenRight (by intro a b ⟨jt, _⟩; exact jt.closed))
          jsubs' values').mp
        exact ih (vs := s'::vs) (by simp_all) (substit.cons (a := TA) (b := s') (by tauto))

      have SNlrtc := (SN.liftRTC (rtcs'.liftAppArg) (j := substituteList.abs ▸ jsubs)).mp SNs1

      exact (SN.subst (j := jsubs) (by rw [substituteList, substituteList.abs])).mpr SNlrtc

  case app Γ' TA TR fn arg fnj argj ih1 ih2 =>
    have tj : [] ⊢ substituteList (fn @ arg) vs : TR := by
      rw [substituteList, substituteList.app]
      exact HasType.app
        (substituteList.preserves fnj (substit.weaken (by tauto)))
        (substituteList.preserves argj (substit.weaken (by tauto)))

    have ⟨_, preservesSN⟩ := ih1 (vs := vs) (substit := substit) values

    have js : [] ⊢ substituteList arg vs : TA :=
      substituteList.preserves argj (substit.weaken (by tauto))
    have SNarg := ih2 (vs := vs) (substit := substit)

    exact (SN.subst (j := tj) (substituteList.app)).mpr
      (preservesSN (substituteList arg vs) js (SNarg values))

/--
The strong normalization theorem: every closed, well-typed term halts.
-/
theorem strongNormalization : ([] ⊢ t : T) -> halts t := by
  intro j
  have SNt := strongNormalizationH j (vs := []) (by simp) pairwise.empty
  exact SNt.halts
