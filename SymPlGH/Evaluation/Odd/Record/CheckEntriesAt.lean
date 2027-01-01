module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutMembersAt
public import SymPlGH.Evaluation.Odd.Phase.CheckEntriesProgram

/-!
# The checking entries of the canonical spanning family at a member

Lemma 15.24 (the sum of `p_j (B_j)_(xx)`; for
the fixed `x, y` the projections act trivially, and these formulas give the three checking entries of
its proof).

At a member `C` of the phase calculation over an abstract action:

* `PhaseComp.checkEntry`: the checking entry `(s, s')` of a member of the canonical family, read through the operator
  coordinates, zero when the class counts do not fit; `canonicalPlacement_isSome`: the canonical placement exists when
  the class counts agree; it routes by its list of source positions (`ordRoute_of_placement`).
* `Realization.hasBlocks_expState`: the realized exponent product has as entries the products of the realized
  generator entries at the blocks (`Realization.blockProd`).
* `Realization.checkEntry_eq`: on a word of read pieces and at any realization of the member, **the checking entry is
  a signed block product**: the Koszul signs of the routing at `s` and `s'`, the sign of the operator coordinates at
  the pulled-back tuples, and the block product of the generators there (`RealizationData.checkEntry_eq` at the
  realization of realization data).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)
open Matrix

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (nthIndexOf swappedRank classCount nthIndexOf_lt getElem_nthIndexOf swappedRank_lt
  canonicalOrd_nodup)
open VerShared (gradedRoute routeExp opCoords)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## The canonical placement -/

/-- The source positions of the canonical placement at the member: position `i` of the word of pieces receives the
`r`-th factor position of its class, `r` its (swapped) rank. -/
def canonicalOrd {Cl : Type} [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (gens : List (C.ColouredGen Cl letterOf)) {n : ℕ} (cls : Fin n → Cl)
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) : List ℕ :=
  List.ofFn fun i => nthIndexOf (expColours gens (List.ofFn nb.1)) (cls i) (swappedRank cls nb.2 i)

/-- **A routing exists at the member for every letter-preserving list of distinct positions.** -/
theorem routeMor_isSome : ∀ (U W : List (Fin V.pieces)) (ord : List ℕ), ord.Nodup →
    ord.length = U.length → W.length = U.length →
    (∀ p (hp : p < ord.length), ord[p] < W.length ∧ W[ord[p]]? = U[p]?) →
      (routeMor C W U ord).isSome
  | [], W, [], _, _, hW, _ => by
    have : W = [] := List.length_eq_zero_iff.mp hW
    subst this
    simp [routeMor]
  | [], _, _ :: _, _, h, _, _ => by simp at h
  | _ :: _, _, [], _, h, _, _ => by simp at h
  | u :: U, W, q :: ord, hnd, hlen, hW, hv => by
    have h0 := hv 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem?_cons_zero] at h0
    simp only [routeMor, h0, and_self, ↓reduceDIte, Option.isSome_map]
    have hq : q ∉ ord := (List.nodup_cons.mp hnd).1
    have hnd' := (List.nodup_cons.mp hnd).2
    apply routeMor_isSome
    · refine hnd'.map_on fun r hr r' hr' he => ?_
      have h1 : r ≠ q := fun e => hq (e ▸ hr)
      have h2 : r' ≠ q := fun e => hq (e ▸ hr')
      split_ifs at he <;> omega
    · simp at hlen ⊢; omega
    · simp at hW ⊢; omega
    · intro p hp
      simp only [List.length_map] at hp
      have hr := hv (p + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.getElem?_cons_succ] at hr
      have hne : ord[p] ≠ q := fun e => hq (e ▸ List.getElem_mem hp)
      simp only [List.getElem_map]
      have hlt := hr.1
      have hW' : (W.take q ++ W.drop (q + 1)).length = W.length - 1 := by simp; omega
      split_ifs with hc
      · refine ⟨by rw [hW']; omega, ?_⟩
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]
        simp only [hc, ↓reduceIte]
        exact hr.2
      · refine ⟨by rw [hW']; omega, ?_⟩
        rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
        have : q + 1 + (ord[p] - 1 - (List.take q W).length) = ord[p] := by simp; omega
        rw [this]
        exact hr.2

/-- **The canonical placement exists at the member when the class counts agree.** -/
theorem canonicalPlacement_isSome {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (gens : List (C.ColouredGen Cl letterOf)) (U : List (Fin V.pieces)) (cls : Fin U.length → Cl)
    (hcls : ∀ i, letterOf (cls i) = U.get i) (nb : (Fin gens.length → ℕ) × (Cl → Bool))
    (hc : ∀ c, (expColours gens (List.ofFn nb.1)).count c = classCount cls c) :
    (canonicalPlacement C U cls gens nb).isSome := by
  obtain ⟨n, b⟩ := nb
  unfold canonicalPlacement
  simp only [hc, implies_true, ↓reduceIte, Option.isSome_map]
  have hmapE : (expColours gens (List.ofFn n)).map letterOf = expWord gens (List.ofFn n) := by
    let _ : LinearOrder Cl := LinearOrder.lift' (Fintype.equivFin Cl) (Fintype.equivFin Cl).injective
    exact map_expColours gens (List.ofFn n)
  have hlenW : (expWord gens (List.ofFn n)).length = (expColours gens (List.ofFn n)).length := by
    rw [← hmapE, List.length_map]
  have hlenU : (expColours gens (List.ofFn n)).length = U.length := by
    rw [← sum_count_eq_length (expColours gens (List.ofFn n))]
    simp only [hc, classCount_eq_count]
    rw [sum_count_eq_length, List.length_ofFn]
  have hr : ∀ i, swappedRank cls b i < (expColours gens (List.ofFn n)).count (cls i) := fun i => by
    rw [hc]; exact swappedRank_lt cls b i
  apply routeMor_isSome
  · exact canonicalOrd_nodup cls b _ hc
  · simp
  · rw [hlenW, hlenU]
  · intro p hp
    simp only [List.length_ofFn] at hp
    simp only [List.getElem_ofFn]
    have hlt := nthIndexOf_lt (expColours gens (List.ofFn n)) (cls ⟨p, hp⟩) _ (hr ⟨p, hp⟩)
    have hltW : nthIndexOf (expColours gens (List.ofFn n)) (cls ⟨p, hp⟩) (swappedRank cls b ⟨p, hp⟩) <
        (expWord gens (List.ofFn n)).length := by rw [hlenW]; exact hlt
    refine ⟨hltW, ?_⟩
    have e := congrArg (fun l : List (Fin V.pieces) =>
      l[nthIndexOf (expColours gens (List.ofFn n)) (cls ⟨p, hp⟩) (swappedRank cls b ⟨p, hp⟩)]?)
      hmapE
    rw [← e, List.getElem?_map, List.getElem?_eq_getElem hlt,
      getElem_nthIndexOf _ _ _ (hr ⟨p, hp⟩), Option.map_some, hcls, List.getElem?_eq_getElem hp]
    rfl

/-- The canonical placement at the member routes by its list of source positions. -/
theorem ordRoute_of_placement {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (gens : List (C.ColouredGen Cl letterOf)) (U : List (Fin V.pieces)) (cls : Fin U.length → Cl)
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) {m : C.NMor [] U}
    (hm : canonicalPlacement C U cls gens nb = some m) :
    OrdRoute (expWord gens (List.ofFn nb.1)) U (canonicalOrd gens cls nb) := by
  obtain ⟨n, b⟩ := nb
  unfold canonicalPlacement at hm
  simp only at hm
  split_ifs at hm with hc
  obtain ⟨φ, hφ, -⟩ := Option.map_eq_some_iff.mp hm
  have hnd := canonicalOrd_nodup cls b _ hc
  obtain ⟨hl, hv, -, -⟩ := routeMor_spec U _ _ φ hnd hφ
  exact ⟨hnd, hl, hv⟩

/-! ## The checking entries -/

variable {P : PhaseRecipe R laws}

/-- **The checking entry of a member** of the canonical family at `(s, s')` at the member: the coordinate of the
realized fibre image at `siteIdx s s'`, with the sign of `opCoords` (zero when the class counts do not fit). -/
def checkEntry (Rz : C.Realization P) {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (gens : List (C.ColouredGen Cl letterOf)) (U : List (Fin V.pieces)) (cls : Fin U.length → Cl)
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (s s' : WordIdx V.spin U) : P.L'.K :=
  match canonicalPlacement C U cls gens nb with
  | some m => sgn P.L'.K (spinorDensity.signExp (siteIdx (parity := V.parity) s s')) *
      Rz.omega' [] U m.1 (siteIdx s s') ()
  | none => 0

namespace Realization

variable (Rz : C.Realization P) {Cl : Type} {letterOf : Cl → Fin V.pieces}

/-- **The block product** of a list of generators at two lists of indices: the indices are cut into the blocks of the
generator words, and the realized generator entries at the blocks are multiplied. -/
def blockProd (seq : List (C.ColouredGen Cl letterOf)) (a a' : List ℕ) : P.L'.K :=
  ((seq.zip (((seq.map fun g => g.word.length).splitLengths a).zip
      ((seq.map fun g => g.word.length).splitLengths a'))).map fun t =>
    natRead (Rz.omega' [] t.1.word t.1.state.1) t.2.1 t.2.2).prod

/-- A realized state whose entries are the block products of a list of generators. -/
def HasBlocks (seq : List (C.ColouredGen Cl letterOf)) {W : List (Fin V.pieces)} (f : C.NMor [] W) : Prop :=
  f.1 ∈ Rz.dom [] W ∧ (seq.map fun g => g.word.length).sum = W.length ∧
    ∀ x x' : WordIdx V.spin W,
      Rz.omega' [] W f.1 (siteIdx (parity := V.parity) x x') () = Rz.blockProd seq (wordIdxNats x) (wordIdxNats x')

/-- The identity of the empty word has blocks. -/
theorem hasBlocks_id : Rz.HasBlocks ([] : List (C.ColouredGen Cl letterOf)) (NMor.id C []) := by
  refine ⟨Rz.id_mem [], rfl, fun x x' => ?_⟩
  erw [Rz.omega'_id [] C.liveWord_nil]
  rfl

/-- A generator in the domain has blocks. -/
theorem hasBlocks_gen (g : C.ColouredGen Cl letterOf) (hg : g.state.1 ∈ Rz.dom [] g.word) :
    Rz.HasBlocks [g] g.state := by
  refine ⟨hg, by simp, fun x x' => ?_⟩
  simp only [blockProd, List.map_cons, List.map_nil, List.splitLengths_cons, List.splitLengths_nil,
    List.zip_cons_cons, List.zip_nil_right, List.prod_cons, List.prod_nil, mul_one]
  rw [List.take_of_length_le (by rw [length_wordIdxNats]), List.take_of_length_le (by rw [length_wordIdxNats]),
    natRead_wordIdxNats]

/-- Blocks are compatible with tensor products. -/
theorem HasBlocks.tensor {s₁ s₂ : List (C.ColouredGen Cl letterOf)} {W₁ W₂ : List (Fin V.pieces)}
    {f : C.NMor [] W₁} {g : C.NMor [] W₂} (hf : Rz.HasBlocks s₁ f) (hg : Rz.HasBlocks s₂ g) :
    Rz.HasBlocks (s₁ ++ s₂) (f.tensor g) := by
  refine ⟨Rz.tensor_mem _ _ hf.1 hg.1, by simp [hf.2.1, hg.2.1], fun z z' => ?_⟩
  obtain ⟨x, y, rfl⟩ := exists_appendIdx z
  obtain ⟨x', y', rfl⟩ := exists_appendIdx z'
  erw [Rz.omega'_tensor _ _ hf.1 hg.1]
  rw [siteKron_siteIdx, hf.2.2, hg.2.2]
  simp only [blockProd, wordIdxNats_appendIdx, List.map_append]
  have hl : ∀ (u : WordIdx V.spin W₁), (s₁.map fun g => g.word.length).sum = (wordIdxNats u).length :=
    fun u => by rw [length_wordIdxNats, hf.2.1]
  rw [splitLengths_append _ _ _ _ (hl x), splitLengths_append _ _ _ _ (hl x'),
    List.zip_append (by simp), List.zip_append (by simp), List.map_append, List.prod_append]

/-- Repeated generator states have blocks. -/
theorem hasBlocks_repState (g : C.ColouredGen Cl letterOf) (hg : g.state.1 ∈ Rz.dom [] g.word) :
    ∀ k, Rz.HasBlocks (List.replicate k g) (repState C g.state k)
  | 0 => Rz.hasBlocks_id
  | k + 1 => (Rz.hasBlocks_gen g hg).tensor Rz (hasBlocks_repState g hg k)

/-- Expanded generator states have blocks. -/
theorem hasBlocks_expState : ∀ (gs : List (C.ColouredGen Cl letterOf)),
    (∀ g ∈ gs, g.state.1 ∈ Rz.dom [] g.word) →
      ∀ ks : List ℕ, Rz.HasBlocks (repSeq gs ks) (expState C gs ks)
  | [], _, _ => Rz.hasBlocks_id
  | _ :: _, _, [] => Rz.hasBlocks_id
  | g :: gs, h, k :: ks =>
    (Rz.hasBlocks_repState g (h g List.mem_cons_self) k).tensor Rz
      (hasBlocks_expState gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) ks)

/-- **The checking entry as a signed block product** at any realization of the member (Lemma 15.24 end), on a word of
read pieces: the tuples `s, s'` are pulled back along the canonical routing, and the entry is the product of the
realized generator entries at the blocks, with the Koszul signs of the routing at `s` and `s'` and the sign of the
operator coordinates (the routing is realized as the signed permutation of its graded routing,
`omega'_route_apply`). -/
theorem checkEntry_eq [Fintype Cl] [DecidableEq Cl] (gens : List (C.ColouredGen Cl letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ Rz.dom [] g.word) (U : List (Fin V.pieces)) (hU : C.LiveWord U)
    (cls : Fin U.length → Cl) (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (m : C.NMor [] U)
    (hm : canonicalPlacement C U cls gens nb = some m)
    (h : OrdRoute (expWord gens (List.ofFn nb.1)) U (canonicalOrd gens cls nb)) (s s' : WordIdx V.spin U) :
    checkEntry Rz gens U cls nb s s' =
      sgn P.L'.K (routeExp U (fun p => (canonicalOrd gens cls nb).getD p 0) s +
          routeExp U (fun p => (canonicalOrd gens cls nb).getD p 0) s' +
          spinorDensity.signExp (siteIdx (parity := V.parity) (h.pull s) (h.pull s'))) *
        Rz.blockProd (repSeq gens (List.ofFn nb.1)) (wordIdxNats (h.pull s)) (wordIdxNats (h.pull s')) := by
  have hb := Rz.hasBlocks_expState gens hgens (List.ofFn nb.1)
  have key : ∀ z a b c B : P.L'.K, z * z = 1 → z * (z * a * b * c * B) = a * b * c * B := by
    intro z a b c B hz
    linear_combination (a * b * c * B) * hz
  obtain ⟨n, b⟩ := nb
  have hm' := hm
  unfold canonicalPlacement at hm'
  simp only at hm'
  split_ifs at hm' with hc
  obtain ⟨φ, hφ, rfl⟩ := Option.map_eq_some_iff.mp hm'
  obtain ⟨-, hv, hconj, -⟩ := routeMor_spec U _ _ φ (canonicalOrd_nodup cls b _ hc) hφ
  have hlive : C.LiveWord (expWord gens (List.ofFn n)) := routeValid_liveWord_src hv hU
  have hstr : C.IsStructuralIn C.Live φ := isStructuralIn_routeMor U _ _ φ hφ hlive
  unfold checkEntry
  rw [hm]
  change sgn P.L'.K _ * Rz.omega' [] U (RecordDatum.ocomp laws φ.1 (expState C gens (List.ofFn n)).1)
    (siteIdx (parity := V.parity) s s') () = _
  rw [Rz.omega'_comp _ _ hb.1 (Rz.ratRead_of_isStructuralIn hstr).1, Matrix.mul_apply]
  simp only [Rz.omega'_route_apply h hconj hstr hlive s s', ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [hb.2.2 (h.pull s) (h.pull s')]
  simp only [Overlap.Moves.sgn_add]
  exact key _ _ _ _ _ (sgn_mul_self_one _)

end Realization

namespace RealizationData

variable (D : C.RealizationData P)

/-- **The checking entry in closed form** at the member (Lemma 15.24 end), on a word of read pieces: read through
`j`, the entry `(s, s')` of a member of the canonical family is the entry of the graded routing conjugate of the
exponent product. -/
theorem map_checkEntry {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (gens : List (C.ColouredGen Cl letterOf)) (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word)
    (U : List (Fin V.pieces)) (hU : C.LiveWord U) (cls : Fin U.length → Cl)
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (m : C.NMor [] U) (hm : canonicalPlacement C U cls gens nb = some m)
    (s s' : WordIdx V.spin U) :
    D.j (checkEntry D.toRealization gens U cls nb s s') =
      (gradedRoute (expWord gens (List.ofFn nb.1)) U (fun p => (canonicalOrd gens cls nb).getD p 0) *
        opOf _ (expState C gens (List.ofFn nb.1)).ω *
        (gradedRoute (expWord gens (List.ofFn nb.1)) U (fun p => (canonicalOrd gens cls nb).getD p 0))ᴴ) s s' := by
  obtain ⟨n, b⟩ := nb
  have hm' := hm
  unfold canonicalPlacement at hm'
  simp only at hm'
  split_ifs at hm' with hc
  obtain ⟨φ, hφ, rfl⟩ := Option.map_eq_some_iff.mp hm'
  obtain ⟨-, hv, hconj, hstr⟩ := routeMor_spec U _ _ φ (canonicalOrd_nodup cls b _ hc) hφ
  have hdom : (φ.comp (expState C gens (List.ofFn n))).1 ∈ D.dom [] U :=
    D.comp_mem _ _ (D.toRealization.hasBlocks_expState gens hgens _).1 (structural_mem_dom D.toRealization hstr)
  unfold checkEntry
  rw [hm]
  simp only
  rw [map_mul, D.map_sgn]
  have h1 := congrFun (congrFun (D.map_omega' _ hdom) (siteIdx (parity := V.parity) s s')) ()
  rw [Matrix.map_apply] at h1
  change _ * D.j (D.omega' [] U _ _ ()) = _
  rw [h1]
  change _ * (φ.comp (expState C gens (List.ofFn n))).ω _ () = _
  have hlive : C.LiveWord (expWord gens (List.ofFn n)) := routeValid_liveWord_src hv hU
  have h2 := hconj hlive (opOf _ (expState C gens (List.ofFn n)).ω)
  rw [opCoords_opOf] at h2
  rw [NMor.ω_comp, h2]
  exact sgn_mul_opCoords_siteIdx U _ s s'

/-- **The checking entry as a signed block product** at the member (Lemma 15.24 end), on a word of read pieces: the
tuples `s, s'` are pulled back along the canonical routing, and the entry is the product of the realized generator
entries at the blocks, with the Koszul signs of the routing at `s` and `s'` and the sign of the operator coordinates
(`Realization.checkEntry_eq`). -/
theorem checkEntry_eq {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (gens : List (C.ColouredGen Cl letterOf)) (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word)
    (U : List (Fin V.pieces)) (hU : C.LiveWord U) (cls : Fin U.length → Cl)
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (m : C.NMor [] U) (hm : canonicalPlacement C U cls gens nb = some m)
    (h : OrdRoute (expWord gens (List.ofFn nb.1)) U (canonicalOrd gens cls nb)) (s s' : WordIdx V.spin U) :
    checkEntry D.toRealization gens U cls nb s s' =
      sgn P.L'.K (routeExp U (fun p => (canonicalOrd gens cls nb).getD p 0) s +
          routeExp U (fun p => (canonicalOrd gens cls nb).getD p 0) s' +
          spinorDensity.signExp (siteIdx (parity := V.parity) (h.pull s) (h.pull s'))) *
        D.toRealization.blockProd (repSeq gens (List.ofFn nb.1)) (wordIdxNats (h.pull s))
          (wordIdxNats (h.pull s')) :=
  D.toRealization.checkEntry_eq gens hgens U hU cls nb m hm h s s'

end RealizationData

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
