module

public import SymPlGH.Paper.Section14RecordDetachedReversed
public import SymPlGH.Paper.Section14RecordDetachedReal
public import SymPlGH.Paper.Section14RecordKitTransportReal
public import SymPlGH.Even.Direct.Even.EvenChartActual

/-!
# The candidate of the completion of an island is a map of the system (Lemma 14.22)

The map `φ_ψ = J_M` of a detached tree, `J_M(e_t) = d^{-1/2} Σ_{x,z} T_t(x,z) h_{zx} ψ`, is a plane gadget: the chart
of the current `M`, the strip of the strand through the contour string `Y` of the island with the vector `ψ` at its
inner face, and the strand closed between the two ports of the chart (proof of Lemma 14.22). At the matrix of the datum:

* `isRealisable_islandChart`: the chart of the current of a vacuum is realisable on its chart word;
* `isRealisableMap_islandCandidate`: for every realisable vector `ψ` on a string of wires `Y`, the candidate
  `J_M` from the dual of the current to `Y` is a realisable map;
* `detachedMapR_scaled_genMap`: the box of a detached tree seen from the face, with its scalar, is a map of the system
  between the wire types of the kit (`genMap`): realisable, and natural on the wires.

Lemma 14.22, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open SymPlGH.CopyPartition
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit
  SymPlGH.Decision.Even.Exist
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- **The chart of the current of a vacuum is realisable** on its chart word `N A_s^∨ A_s` (the inclusion `j_M`, the
bent range projection of the letter of the current). -/
theorem isRealisable_islandChart {s : Bool} {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) :
    IsRealisable X (chartWord (𝕋) (routeExtraction X) s ω)
      (fun o => (𝕋).old.coupon ((routeIslands X s).chart ω) [] (chartWord (𝕋) (routeExtraction X) s ω) o []) := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) (routeTyping X)
  have hn : (routeExtraction X).vacLetter ω ∈ (𝕋).oldLetters := (routeExtraction X).letterOld s ω hω
  have rail : OnRail X (chartWord (𝕋) (routeExtraction X) s ω) := by
    intro a ha
    simp only [chartWord, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact List.mem_append_left _ hn
    · exact onRail_strand s true _ List.mem_cons_self
    · exact onRail_strand s false _ List.mem_cons_self
  obtain ⟨M, rfl⟩ := EvenTableInputs.mem_vacua fit s ω hω
  have hch : (routeIslands X s).chart (EvenTableInputs.labelNumber
      (.vacuum s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period))) =
      EvenTableInputs.labelNumber
        (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) :=
    EvenTableInputs.atVacuum_number (St := NormalState D period) (Cat := SeedCat D period) s
      (fun M => EvenTableInputs.labelNumber
        (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period))) 0 M
  have hw : chartWord (𝕋) (routeExtraction X) s (EvenTableInputs.labelNumber
      (.vacuum s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period))) =
      (routeLetters X).chartWordOf s M := by
    simp [chartWord, routeExtraction_vacLetter X s M, EvenTableLetters.chartWordOf, fit.strand]
  have hmem : EvenTableInputs.labelNumber
      (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) ∈ (𝕋).charts s := by
    rw [fit.charts s]; exact EvenTableInputs.chart_mem_chartList s M
  obtain ⟨G, c, hc, hG⟩ := (routeTableInputs X).chart_actualAt (𝕋) fit rfl s M
  rw [hw] at rail ⊢
  rw [hch]
  have P := (RangeMap.ofCompress G
    (RangeMap.projector (routeRailCoords X).empty (routeRailCoords X).currentLength (routeRailCoords X).projection
      [] (by simp))
    (RangeMap.projector (routeRailCoords X).empty (routeRailCoords X).currentLength (routeRailCoords X).projection
      _ rail)).smul hc
  refine Or.inl (P.congr_valid fun o i vo vi => ?_)
  cases vi
  rw [fit.coupon, ← (routeTableInputs X).alphabet_coupon_chart (𝕋) fit s hmem]
  exact (hG o [] vo List.Forall₂.nil).symm

/-- **The candidate of the completion is a realisable map** (Lemma 14.22): for a vacuum `ω` of the side `s` and a
realisable vector `ψ` on a string of wires `Y`, the map `J_M(e_t) = c Σ_{x,z} T_t(x,z) h_{zx} ψ` from the dual of the
current of `ω` to `Y` is realisable: the chart of the current, the strip of the strand through `Y` with `ψ` at its
inner face, and the strand closed between the two ports of the chart. -/
theorem isRealisableMap_islandCandidate {s : Bool} {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) (c : (routeLetters X).K.K)
    {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) {ψ : List ℕ → (routeLetters X).K.K} (hψ : IsRealisable X Y ψ) :
    IsRealisableMap X [((routeExtraction X).vacLetter ω, true)] Y
      (fun y i => islandCandidate (𝕋) (routeExtraction X) s (routeIslands X s).chart c ω Y ψ (i.headD 0) y) := by
  set n := (routeExtraction X).vacLetter ω with hn_def
  set A := (𝕋).L.strand s with hA
  set ch : List ℕ → (routeLetters X).K.K :=
    fun o => (𝕋).old.coupon ((routeIslands X s).chart ω) [] (chartWord (𝕋) (routeExtraction X) s ω) o [] with hch
  have hn : n ∈ (𝕋).oldLetters := (routeExtraction X).letterOld s ω hω
  have rn : OnRail X [(n, false)] := onRail_old (by simpa using hn)
  have rA : OnRail X [(A, false)] := onRail_strand s false
  have rAt : OnRail X [(A, true)] := onRail_strand s true
  have rY : OnRail X Y := onRail_old hY
  have dA : ∀ a : ℕ, a < (𝕋).q → Valid (𝕋).alphabet.dim [(A, false)] [a] := fun a ha =>
    List.Forall₂.cons (by rw [hA, (𝕋).dim_strand s]; exact ha) List.Forall₂.nil
  -- the chart, rotated to `A N A^∨` and its last port turned
  have C0 : IsRealisable X ([(n, false), (A, true)] ++ [(A, false)]) ch := isRealisable_islandChart hω
  obtain ⟨χ1, r1, e1⟩ := real_rot (W := [(n, false), (A, true)]) (R := [(A, false)]) (rn.append rAt) rA C0
  have r1' : IsRealisable X ([(A, false), (n, false)] ++ [(A, false)]) χ1 :=
    real_cast (real_flipLast s true (U := [(A, false), (n, false)]) (real_cast r1 (by simp [hA]))) (by simp [hA])
  -- the strip of the strand through `Y`, the chart at its inner face
  obtain ⟨χ2, r2, e2⟩ := real_strip s Y (Z := [(A, false), (n, false)]) hY (rA.append rn) r1'
  -- `ψ` closed against the dual of `Y`
  have rZ : OnRail X ([(A, false), (n, false)] ++ Y ++ [(A, false)]) := (((rA.append rn)).append rY).append rA
  obtain ⟨χ3, r3, e3⟩ := real_juxt rY (rY.dual.append rZ) hψ
    (real_cast r2 (by simp only [List.append_assoc, hA]))
  have r4 := real_close (Y₁ := []) (Y := Y) (Y₂ := [(A, false), (n, false)] ++ Y ++ [(A, false)]) onRail_nil rY rZ
    (real_cast r3 (by simp only [List.nil_append, List.append_assoc]))
  simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_zero] at r4
  -- the outer port of the strand rotated to the front, turned, and closed against the inner port of the chart
  obtain ⟨χ5, r5, e5⟩ := real_rot (W := [(A, false), (n, false)] ++ Y) (R := [(A, false)]) ((rA.append rn).append rY)
    rA r4
  have r5' := real_flipFirst s false (U := [(A, false), (n, false)] ++ Y) r5
  have r6 := real_close (Y₁ := []) (Y := [(A, true)]) (Y₂ := [(n, false)] ++ Y) onRail_nil rAt (rn.append rY)
    (real_cast r5' (by simp [WordNode.dualWord, hA]))
  simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_zero] at r6
  have hY' : ∀ a ∈ (n, false) :: Y, a.1 ∈ (𝕋).oldLetters := fun a ha =>
    (List.mem_cons.1 ha).elim (fun e => e ▸ hn) (hY a)
  have B := IsRealisableMap.bendOutHead (U := []) (V := Y) (N := n) (by simp) hY hn
    (real_cast r6 (by simp))
  refine (B.const_mul c).congr_valid fun o i vo vi => ?_
  obtain ⟨t, rfl, ht⟩ : ∃ t, i = [t] ∧ t < (𝕋).alphabet.dim n := by
    rcases vi with _ | ⟨ht, vi⟩
    cases vi
    exact ⟨_, rfl, ht⟩
  have lo : o.length = Y.length := valid_length vo
  have vt : Valid (𝕋).alphabet.dim [(n, false)] [t] := List.Forall₂.cons ht List.Forall₂.nil
  simp only [List.take_succ_cons, List.take_zero, List.headD_cons, List.singleton_append]
  show c * sumOver (𝕋).alphabet.dim [(A, true)] (fun p => χ5 ((p ++ p.reverse) ++ t :: o)) = _
  unfold islandCandidate
  congr 1
  rw [sumOver_one_letter]
  simp only [List.reverse_singleton]
  rw [hA, (𝕋).dim_strand s]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : a.val < (𝕋).q := a.isLt
  have haA : a.val < (𝕋).alphabet.dim A := by rw [hA, (𝕋).dim_strand s]; exact ha
  rw [show [a.val] ++ [a.val] ++ t :: o = [a.val] ++ (a.val :: t :: o) by simp, e5 _ _ (dA _ ha),
    show a.val :: t :: o ++ [a.val] = [a.val, t] ++ o ++ [a.val] by simp]
  simp only [← sumOver_mul_left]
  rw [← sumOver_fin_sum, ← (𝕋).sumOver_old_dim Y hY]
  refine sumOver_congr _ Y fun x vx => ?_
  rw [show x ++ x.reverse ++ ([a.val, t] ++ o ++ [a.val]) = x ++ (x.reverse ++ [a.val, t] ++ o ++ [a.val]) by simp,
    e3 _ _ vx, e2 _ _ _ _ (valid_dualWord_reverse vx) (List.Forall₂.cons haA vt) vo ha, List.reverse_reverse,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show [a.val, t] ++ [i.val] = [a.val] ++ [t, i.val] by simp, e1 _ _ (dA _ ha)]
  simp only [hch, List.cons_append, List.nil_append]
  ring

attribute [local instance] Classical.propDecidable

/-- **Lemma 14.22: the box of a detached tree seen from the face, with its scalar, is a map of the system** between
the wire types of the kit: the candidate `J_M` of the completion of the island, read on the expansions of the wire
types, is realisable and commutes with the passages of both colours. -/
theorem detachedMapR_scaled_genMap (s : Bool) (t : RTree) (ws : WordProgram) (nm : Naming) (letters : List ℕ)
    (hw : (t.toCTree ws nm).WF (Ks (routeBlocks X) s) letters)
    (hd : (t.toCTree ws nm).DecsIn ((routeBlocks X).decs s)) (hl : (t.toCTree ws nm).leaves = [])
    {N : ℕ} (hN : detachedTest X (s, t, ws) = some N) :
    genMap (routeBlocks X) (detachedMapR X t ws N).src (detachedMapR X t ws N).tgt
      (NVal.smul (detachedScale X N) (detachedMapR X t ws N)).f := by
  obtain ⟨ω, hω, rfl⟩ : ∃ ω, ω ∈ (𝕋).vacua s ∧ N = bankBlock s ω := by
    have hN' := hN
    unfold detachedTest at hN'
    obtain ⟨ω, hω, e⟩ := Option.map_eq_some_iff.mp hN'
    obtain ⟨hvac, -, -⟩ := GTree.chooseWire_spec (𝕋) s (routeLetters X).K.complexEmbedding
      (routeLetters X).star_emb (routeIslands X s) _ hω
    exact ⟨ω, hvac, e.symm⟩
  obtain ⟨-, -, good, eW⟩ := detached_setup s t ws nm letters hw hd hl
  set W := (t.toCTree ws nm0).word (Ks (routeBlocks X) s) with hW
  have eW' : (t.toCTree ws nm).word (Ks (routeBlocks X) s) = W := by
    rw [hW, toCTree_word]
  have hU : expandW (routeBlocks X).wl [(bankBlock s ω, false)] = [((routeExtraction X).vacLetter ω, true)] := by
    show wholeWord (routeBlocks X).wl (bankBlock s ω, false) ++ [] = _
    rw [List.append_nil]
    exact routeWl_bank hω
  have hV : expandW (routeBlocks X).wl (WordNode.dualWord W) = (detachedG X s t ws).word := by
    rw [expandW_dualWord, eW, eW']
  have htgt : (detachedMapR X t ws (bankBlock s ω)).tgt = WordNode.dualWord W := by
    simp only [detachedMapR, NVal.revOut, detachedMap, (bankBlock_digits s ω).2.2, hW]
  rw [detachedMapR_src, htgt]
  refine ⟨1, fun y i => islandCandidate (𝕋) (routeExtraction X) s (routeIslands X s).chart
    ((routeIslands X s).candidateScale ω : _) ω (detachedG X s t ws).word ((detachedG X s t ws).psi (𝕋) s)
      (i.headD 0) y, ⟨?_, ?_⟩, ?_⟩
  · rw [hU, hV]
    exact isRealisableMap_islandCandidate hω _ ((detachedG X s t ws).good_word (𝕋) s good)
      (GTree.psi_real s _ good)
  · rw [hU, hV]
    exact detachedMap_natural s t ws nm letters hw hd hl hN
  · intro y x vy vx
    have ly : y.length = W.length := by
      have := valid_length vy
      rw [SymPlGH.Record.Direct.length_dualWord] at this
      exact this
    obtain ⟨x₀, rfl⟩ : ∃ x₀, x = [x₀] := by
      have := valid_length vx
      match x, this with
      | [x₀], _ => exact ⟨x₀, rfl⟩
    have ex : (expandI (routeLetters X).dim (routeBlocks X).wl [(bankBlock s ω, false)] [x₀]).headD 0 = x₀ := by
      show (wholeIdx (routeLetters X).dim (routeBlocks X).wl (bankBlock s ω, false) x₀ ++ []).headD 0 = x₀
      simp only [wholeIdx, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      show (unflat (SymPlGH.Decision.Even.Cert.dimsOf (routeLetters X).dim (routeWl X (bankBlock s ω))) x₀).headD 0
        = x₀
      rw [routeWl_bank hω]
      simp [unflat, SymPlGH.Decision.Even.Cert.dimsOf]
    have ey : wireIdx (routeBlocks X) W y.reverse =
        expandI (routeLetters X).dim (routeBlocks X).wl (WordNode.dualWord W) y := by
      rw [wireIdx, ← expandI_dualWord W y.reverse (by simpa using ly), List.reverse_reverse]
    simp only [NVal.smul, detachedMapR, NVal.revOut, detachedMap, detachedScale, ex, ← ey, one_mul]
    rw [islandCandidate_scale (c := ((routeIslands X s).candidateScale ω : (routeLetters X).K.K)), map_mul]
    have h2 := (bankBlock_digits s ω).2.1
    have h3 := (bankBlock_digits s ω).2.2
    rw [h3, ← hW, h2]
    rfl

end Route

end SymPlGH.Paper.Section14Record
