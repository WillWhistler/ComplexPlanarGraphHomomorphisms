module

public import SymPlGH.Paper.Section15PieceTransport
public import SymPlGH.Evaluation.Odd.Record.Member.MemberReach

/-!
# Lemma 15.17(d) for a whole piece from one transport on each side

In the setting of `Section15PieceTransport`, the inputs at a whole piece `Θ` are reduced to the two
transports that the paper's argument on minimal projections provides (`WholeTransports`): for a
minimal available `k` with `Θk ≠ 0` a minimal available `e` with `eΘk = Θk`, and for a minimal
available `h` with `hΘ ≠ 0` a minimal available `k` with `hΘk = hΘ`.

* `exists_right_of_wholeTransports`, `exists_left_of_wholeTransports`: `hΘ = Θk` for a matching
  minimal projection on the other side, the two transports meeting at a minimal projection;
* `availableDichotomy_of_wholeTransports`: the dichotomy at a minimal projection on either side;
* `piece_transport_of_wholeTransports`, `piece_transport_of_wholeTransports_supports`: **Lemma
  15.17(d) for a whole piece**, for all minimal projections and for those under the two supports;
* `transportClassSum_pass_of_wholeTransports`: the projections of the classes pass every piece.

Paper: Lemma 15.17(d); Section 15.12, Step 9, the paragraph on minimal projections.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}


/-- **The two transports at a whole piece**: for a minimal available `k` with `Θk ≠ 0` a minimal
available `e` with `eΘk = Θk`, and for a minimal available `h` with `hΘ ≠ 0` a minimal available `k`
with `hΘk = hΘ`. -/
structure WholeTransports (laws : R.Laws) (Av : (R.Reg → L.K) → Prop) {c : Fin R.letters}
    (Θ : R.OMap [c] [c]) : Prop where
  right : ∀ k, R.MinimalAvail Av k → rcut laws k Θ ≠ 0 →
    ∃ e, R.MinimalAvail Av e ∧ ocut R e (rcut laws k Θ) = rcut laws k Θ
  left : ∀ h, R.MinimalAvail Av h → ocut R h Θ ≠ 0 →
    ∃ k, R.MinimalAvail Av k ∧ ocut R h (rcut laws k Θ) = ocut R h Θ

variable {laws : R.Laws} {Av : (R.Reg → L.K) → Prop}
  (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
  (hmul : ∀ x y, Av x → Av y → Av (R.prod x y))
  {c : Fin R.letters} {Θ : R.OMap [c] [c]}

include hAv hmul in
/-- **Existence on the right**: for a minimal available `h` with `hΘ ≠ 0` there is a minimal
available `k` with `hΘ = Θk`. -/
theorem exists_right_of_wholeTransports (T : WholeTransports laws Av Θ) {h : R.Reg → L.K}
    (hh : R.MinimalAvail Av h) (hlive : ocut R h Θ ≠ 0) :
    ∃ k, R.MinimalAvail Av k ∧ ocut R h Θ = rcut laws k Θ := by
  obtain ⟨k, hk, hhk⟩ := T.left h hh hlive
  have hk0 : rcut laws k Θ ≠ 0 := fun h0 => hlive (by rw [← hhk, h0, ocut_zero])
  obtain ⟨e, he, hek⟩ := T.right k hk hk0
  have heh : h = e := by
    by_contra hne
    apply hlive
    rw [← hhk, ← hek, ocut_ocut laws, minimalAvail_orth hAv hmul laws hh he hne, ocut_zero_left]
  subst heh
  exact ⟨k, hk, hhk.symm.trans hek⟩

include hAv hmul in
/-- **Existence on the left**: for a minimal available `k` with `Θk ≠ 0` there is a minimal
available `h` with `hΘ = Θk`. -/
theorem exists_left_of_wholeTransports (T : WholeTransports laws Av Θ) {k : R.Reg → L.K}
    (hk : R.MinimalAvail Av k) (hlive : rcut laws k Θ ≠ 0) :
    ∃ h, R.MinimalAvail Av h ∧ ocut R h Θ = rcut laws k Θ := by
  obtain ⟨e, he, hek⟩ := T.right k hk hlive
  obtain ⟨hec, -⟩ := hAv e he.1
  obtain ⟨hkc, -⟩ := hAv k hk.1
  have he0 : ocut R e Θ ≠ 0 := fun h0 => hlive (by rw [← hek, ← rcut_ocut laws hec, h0, rcut_zero_right])
  obtain ⟨k', hk', hek'⟩ := exists_right_of_wholeTransports hAv hmul T he he0
  obtain ⟨hk'c, -⟩ := hAv k' hk'.1
  have hkk : k' = k := by
    by_contra hne
    apply hlive
    rw [← hek, ← rcut_ocut laws hec, hek', rcut_rcut hk'c hkc,
      minimalAvail_orth hAv hmul laws hk' hk hne, rcut_zero_left]
  subst hkk
  exact ⟨e, he, hek'⟩

include hAv hmul in
/-- **The dichotomy at a minimal projection on either side** from the two transports. -/
theorem availableDichotomy_of_wholeTransports (T : WholeTransports laws Av Θ) :
    AvailableDichotomy laws Av Θ where
  left e k he hkA := by
    obtain ⟨hec, -⟩ := hAv e he.1
    obtain ⟨hkc, -⟩ := hAv k hkA
    by_cases h0 : ocut R e Θ = 0
    · left
      rw [← rcut_ocut laws hec, h0, rcut_zero_right]
    obtain ⟨k', hk', hek'⟩ := exists_right_of_wholeTransports hAv hmul T he h0
    obtain ⟨hk'c, hk'k'⟩ := hAv k' hk'.1
    have hle : R.prod (R.prod k' k) k' = R.prod k' k := by
      rw [R.prod_comm_of_central hk'c k, R.prod_assoc laws, hk'k']
    rw [← rcut_ocut laws hec, hek', rcut_rcut hk'c hkc]
    rcases hk'.2.2 _ (hmul _ _ hk'.1 hkA) hle with h1 | h1
    · left
      rw [h1, rcut_zero_left]
    · right
      rw [h1]
  right e k heA hk := by
    obtain ⟨hec, -⟩ := hAv e heA
    by_cases h0 : rcut laws k Θ = 0
    · left
      rw [h0, ocut_zero]
    obtain ⟨h, hh, hhk⟩ := exists_left_of_wholeTransports hAv hmul T hk h0
    obtain ⟨hhc, hhh⟩ := hAv h hh.1
    have hle : R.prod (R.prod e h) h = R.prod e h := by rw [R.prod_assoc laws, hhh]
    rw [← hhk, ocut_ocut laws]
    rcases hh.2.2 _ (hmul _ _ heA hh.1) hle with h1 | h1
    · left
      rw [h1, ocut_zero_left]
    · right
      rw [h1]

include hAv hmul in
/-- **Lemma 15.17(d) for a whole piece**, from the two transports: for minimal available `h` and
`k`, either `hΘ = Θk ≠ 0` or `hΘk = 0`; for every minimal `h` with `hΘ ≠ 0` there is exactly one
minimal `k` with `hΘ = Θk`, and for every minimal `k` with `Θk ≠ 0` exactly one minimal `h`. -/
theorem piece_transport_of_wholeTransports (T : WholeTransports laws Av Θ) :
    (∀ h k, R.MinimalAvail Av h → R.MinimalAvail Av k →
      (ocut R h Θ = rcut laws k Θ ∧ rcut laws k Θ ≠ 0) ∨ ocut R h (rcut laws k Θ) = 0) ∧
    (∀ h, R.MinimalAvail Av h → ocut R h Θ ≠ 0 →
      ∃! k, R.MinimalAvail Av k ∧ ocut R h Θ = rcut laws k Θ) ∧
    (∀ k, R.MinimalAvail Av k → rcut laws k Θ ≠ 0 →
      ∃! h, R.MinimalAvail Av h ∧ ocut R h Θ = rcut laws k Θ) := by
  refine ⟨fun h k hh hk => cut_dichotomy (availableDichotomy_of_wholeTransports hAv hmul T) hh hk,
    fun h hh hlive => ?_, fun k hk hlive => ?_⟩
  · obtain ⟨k, hk, he⟩ := exists_right_of_wholeTransports hAv hmul T hh hlive
    exact ⟨k, ⟨hk, he⟩, fun k' hk' =>
      (right_transport_unique hAv hmul hk hk'.1 (he.symm.trans hk'.2) (he ▸ hlive)).symm⟩
  · obtain ⟨h, hh, he⟩ := exists_left_of_wholeTransports hAv hmul T hk hlive
    exact ⟨h, ⟨hh, he⟩, fun h' hh' =>
      (left_transport_unique hAv hmul laws hh hh'.1 (he.trans hh'.2.symm) (he ▸ hlive)).symm⟩

include hAv hmul in
/-- **Lemma 15.17(d) for a whole piece under its two supports**, from the two transports: for
minimal available `h ≤ Q'` and `k ≤ Q`, either `hΘ = Θk ≠ 0` or `hΘk = 0`; for every such `h`
exactly one such `k` has `hΘ = Θk`, and for every such `k` exactly one such `h`. -/
theorem piece_transport_of_wholeTransports_supports (T : WholeTransports laws Av Θ) {Q' Q : R.Reg → L.K}
    (hS : PieceSupports laws Av Θ Q' Q) :
    (∀ h k, R.MinimalAvail Av h → R.prod h Q' = h → R.MinimalAvail Av k → R.prod k Q = k →
      (ocut R h Θ = rcut laws k Θ ∧ rcut laws k Θ ≠ 0) ∨ ocut R h (rcut laws k Θ) = 0) ∧
    (∀ h, R.MinimalAvail Av h → R.prod h Q' = h →
      ∃! k, R.MinimalAvail Av k ∧ R.prod k Q = k ∧ ocut R h Θ = rcut laws k Θ) ∧
    (∀ k, R.MinimalAvail Av k → R.prod k Q = k →
      ∃! h, R.MinimalAvail Av h ∧ R.prod h Q' = h ∧ ocut R h Θ = rcut laws k Θ) := by
  obtain ⟨hD, hR, hL⟩ := piece_transport_of_wholeTransports hAv hmul T
  refine ⟨fun h k hh _ hk _ => hD h k hh hk, fun h hh hhQ => ?_, fun k hk hkQ => ?_⟩
  · obtain ⟨hhc, hhh⟩ := hAv h hh.1
    have hlive : ocut R h Θ ≠ 0 := fun h0 => hh.2.1 (hS.left_faithful h hhc hhh hhQ h0)
    obtain ⟨k, ⟨hk, he⟩, hu⟩ := hR h hh hlive
    exact ⟨k, ⟨hk, le_right_support hAv hmul hS hk (he ▸ hlive), he⟩,
      fun k' hk' => hu k' ⟨hk'.1, hk'.2.2⟩⟩
  · obtain ⟨hkc, hkk⟩ := hAv k hk.1
    have hlive : rcut laws k Θ ≠ 0 := fun h0 => hk.2.1 (hS.right_faithful k hkc hkk hkQ h0)
    obtain ⟨h, ⟨hh, he⟩, hu⟩ := hL k hk hlive
    exact ⟨h, ⟨hh, le_left_support hAv hmul hS hh (he ▸ hlive), he⟩,
      fun h' hh' => hu h' ⟨hh'.1, hh'.2.2⟩⟩

variable {ι : Type} {cs : ι → Fin R.letters} (Θs : ∀ i, R.OMap [cs i] [cs i])

include hAv hmul in
/-- **The projections of the classes pass every piece**, from the two transports at every piece of
the family: `c_κ Θ_i = Θ_i c_κ`. -/
theorem transportClassSum_pass_of_wholeTransports (T : ∀ i, WholeTransports laws Av (Θs i))
    (s : R.Reg → L.K) (i : ι) :
    ocut R (transportClassSum laws Av Θs s) (Θs i) = rcut laws (transportClassSum laws Av Θs s) (Θs i) := by
  classical
  unfold transportClassSum
  set F := (finite_centralIdem laws).toFinset.filter (TransportClass laws Av Θs s) with hF
  have memF := fun h => (mem_transportClassFinset (laws := laws) (s := s) (h := h) hAv Θs)
  rw [ocut_finsum_left, rcut_finsum_left]
  conv_lhs => rw [← Finset.sum_filter_ne_zero]
  conv_rhs => rw [← Finset.sum_filter_ne_zero]
  have hex : ∀ h ∈ F.filter (fun h => ocut R h (Θs i) ≠ 0),
      ∃ k, R.MinimalAvail Av k ∧ ocut R h (Θs i) = rcut laws k (Θs i) := fun h hh => by
    obtain ⟨hhF, hlive⟩ := Finset.mem_filter.mp hh
    exact exists_right_of_wholeTransports hAv hmul (T i) ((memF h).mp hhF).1 hlive
  let τ : ∀ h ∈ F.filter (fun h => ocut R h (Θs i) ≠ 0), R.Reg → L.K := fun h hh => (hex h hh).choose
  have hτ : ∀ h hh, R.MinimalAvail Av (τ h hh) ∧ ocut R h (Θs i) = rcut laws (τ h hh) (Θs i) :=
    fun h hh => (hex h hh).choose_spec
  refine Finset.sum_bij τ (fun h hh => ?_) (fun h₁ hh₁ h₂ hh₂ he => ?_) (fun k hk => ?_)
    (fun h hh => (hτ h hh).2)
  · obtain ⟨hhF, hlive⟩ := Finset.mem_filter.mp hh
    have hc := (memF h).mp hhF
    have hstep : TransportStep laws Av Θs h (τ h hh) :=
      ⟨hc.1, (hτ h hh).1, i, (hτ h hh).2, (hτ h hh).2 ▸ hlive⟩
    refine Finset.mem_filter.mpr ⟨(memF _).mpr ⟨(hτ h hh).1, Relation.EqvGen.trans _ _ _ hc.2
      (Relation.EqvGen.rel _ _ hstep)⟩, (hτ h hh).2 ▸ hlive⟩
  · obtain ⟨hhF₁, hlive₁⟩ := Finset.mem_filter.mp hh₁
    obtain ⟨hhF₂, -⟩ := Finset.mem_filter.mp hh₂
    refine left_transport_unique hAv hmul laws ((memF h₁).mp hhF₁).1 ((memF h₂).mp hhF₂).1 ?_ hlive₁
    rw [(hτ h₁ hh₁).2, (hτ h₂ hh₂).2, he]
  · obtain ⟨hkF, hlive⟩ := Finset.mem_filter.mp hk
    have hkc := (memF k).mp hkF
    obtain ⟨h, hh, he⟩ := exists_left_of_wholeTransports hAv hmul (T i) hkc.1 hlive
    have hstep : TransportStep laws Av Θs h k := ⟨hh, hkc.1, i, he, hlive⟩
    have hhc : TransportClass laws Av Θs s h :=
      ⟨hh, Relation.EqvGen.trans _ _ _ hkc.2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep))⟩
    have hmem : h ∈ F.filter (fun h => ocut R h (Θs i) ≠ 0) :=
      Finset.mem_filter.mpr ⟨(memF h).mpr hhc, he ▸ hlive⟩
    refine ⟨h, hmem, ?_⟩
    exact right_transport_unique hAv hmul (hτ h hmem).1 hkc.1 ((hτ h hmem).2.symm.trans he)
      ((hτ h hmem).2 ▸ he ▸ hlive)

end SymPlGH.Paper.Section15
