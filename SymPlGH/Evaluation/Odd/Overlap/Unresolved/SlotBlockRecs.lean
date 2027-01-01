module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotBlockOut
public import SymPlGH.Evaluation.Odd.Record.KernelLists

/-!
# The records of a nonzero block

Theorem 15.22.

A nonzero block spinor, transported to the factor word and reordered (pairs first, then the
labelled slots and the padding), is the product of normalised pair spinors and a rest spinor
(`block_split`, `prod_normal`). The pair spinors sit on two paired slot types; the rest spinor sits
on non-paired slot types and has the modulus property (`rest_modulus`). Read back in the order of
the factor word this is the Koszul-signed product of the records (`block_recs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix Koszul
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)

section Words

variable {S : SiteAlphabet}

/-- Setting one entry of a list does not change the others. -/
theorem getD_set_ne (l : List ℕ) {i j : ℕ} (h : i ≠ j) (v : ℕ) : (l.set i v).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- Reading a list at the position just set returns the new value. -/
theorem getD_set_eq (l : List ℕ) {i : ℕ} (h : i < l.length) (v : ℕ) : (l.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]
  rfl

/-- The parity at a position with letter `f` is the parity of `f` at the index there. -/
theorem parL_of_getElem? {u : List (Fin S.types)} {i : ℕ} {f : Fin S.types} (h : u[i]? = some f)
    (y : List ℕ) : parL u y i = S.parity f (y.getD i 0) := by
  have hi : i < u.length := by
    by_contra hi; rw [List.getElem?_eq_none (by omega)] at h; simp at h
  have hf : u[i] = f := by rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h
  unfold parL
  simp only [hi, ↓reduceDIte]
  rw [hf]

/-- A tuple with two prescribed consecutive entries. -/
theorem exists_pair_entry (u : List (Fin S.types)) (z0 : SpinIdx S u) (i : ℕ) {f f' : Fin S.types}
    (hf : u[i]? = some f) (hf' : u[i + 1]? = some f') {v0 v1 : ℕ} (hv0 : v0 < S.spin f)
    (hv1 : v1 < S.spin f') :
    ∃ a : SpinIdx S u, (idxList a).getD i 0 = v0 ∧ (idxList a).getD (i + 1) 0 = v1 := by
  have hi1 : i + 1 < u.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hf'; simp at hf'
  have hi : i < u.length := by omega
  have hu : u[i] = f := by rw [List.getElem?_eq_getElem hi] at hf; exact Option.some.inj hf
  have hu' : u[i + 1] = f' := by rw [List.getElem?_eq_getElem hi1] at hf'; exact Option.some.inj hf'
  obtain ⟨a1, ha1⟩ := exists_idx_set u z0 i hi v0 (by rw [hu]; exact hv0)
  obtain ⟨a, ha⟩ := exists_idx_set u a1 (i + 1) hi1 v1 (by rw [hu']; exact hv1)
  have hlen : (idxList a1).length = u.length := length_idxList a1
  refine ⟨a, ?_, ?_⟩
  · rw [ha, getD_set_ne _ (by omega), ha1, getD_set_eq _ (by rw [length_idxList]; exact hi)]
  · rw [ha, getD_set_eq _ (by rw [hlen]; exact hi1)]

end Words

variable {S : SiteAlphabet} {L : ExactFieldPresentation} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {F : ∀ t, SiteFactorization C t} (Z : SiteSplit C F)
  (w : List (Fin S.types)) (partner : Slot F w → Slot F w)

/-- The slot type of an unlabelled slot of a block. -/
abbrev pf (s : Slot F w) : Fin Z.S'.types := Z.factor w[s.1] (Z.slot w[s.1] s.2)

/-- The record of the pair `m` of a block, with the normalised pair coordinates `Φ`. -/
def pairRec (Φ : Fin (firsts Z w partner).length → ℕ → ℕ → ℂ)
    (m : Fin (firsts Z w partner).length) : SpinRec Z.S' where
  sites := [pf Z w (firsts Z w partner)[m], pf Z w (partner (firsts Z w partner)[m])]
  coeff ℓ := if ℓ ∈ indexLists Z.S'
      [pf Z w (firsts Z w partner)[m], pf Z w (partner (firsts Z w partner)[m])] then
    Φ m (ℓ.getD 0 0) (ℓ.getD 1 0) else 0
  pos := [bpos Z w (firsts Z w partner)[m], bpos Z w (partner (firsts Z w partner)[m])]

/-- The record of the rest of a block. -/
def restRec (χ : SpinIdx Z.S' (rword Z w partner) → ℂ) : SpinRec Z.S' where
  sites := rword Z w partner
  coeff ℓ := ∑ b : SpinIdx Z.S' (rword Z w partner), if idxList b = ℓ then χ b else 0
  pos := restPos Z w partner

/-- The coefficient of the rest record is `χ`. -/
theorem restRec_coeff (χ : SpinIdx Z.S' (rword Z w partner) → ℂ)
    (b : SpinIdx Z.S' (restRec Z w partner χ).sites) :
    (restRec Z w partner χ).coeff (idxList b) = χ b :=
  sumIdx_eq _ _ b

/-- The positions of the pair records followed by the rest record are the block order. -/
theorem flatMap_recs (Φ : Fin (firsts Z w partner).length → ℕ → ℕ → ℂ)
    (χ : SpinIdx Z.S' (rword Z w partner) → ℂ) :
    (List.ofFn (pairRec Z w partner Φ) ++ [restRec Z w partner χ]).flatMap SpinRec.pos =
      blockOrder Z w partner := by
  rw [List.flatMap_append, blockOrder, pairPos]
  congr 1
  · rw [List.flatMap_def, List.flatMap_def, List.map_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map (firsts Z w partner)
      (fun s => [bpos Z w s, bpos Z w (partner s)])
  · simp [restRec]

/-- The parities of an assignment are the list parities of its letters. -/
alias parityAt_eq := SymPlGH.Evaluation.Odd.Record.KernelLists.parityAt_eq_parL

/-- Reading the relabelled letters at `i` reads the original letters at `π[i]`. -/
theorem getD_relabel {π : List ℕ} {i p : ℕ} (h : π[i]? = some p) (Y : List ℕ) :
    (relabelLetters π Y).getD i 0 = Y.getD p 0 := by
  unfold relabelLetters
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]
  rfl

variable {partner}
  (hpart : PartnerInvolution partner)

include hpart

omit hpart in
/-- Each first slot of a pair is unlabelled. -/
theorem unlab_first (m : Fin (firsts Z w partner).length) :
    Unlab (F w[(firsts Z w partner)[m].1]) (firsts Z w partner)[m].2 :=
  ((mem_firsts Z w partner).mp (List.getElem_mem _)).1

/-- The block word has the pair factors of each pair at positions `2m` and `2m + 1`. -/
theorem bword_pf (m : Fin (firsts Z w partner).length) :
    (bword Z w partner)[2 * m.val]? = some (pf Z w (firsts Z w partner)[m]) ∧
      (bword Z w partner)[2 * m.val + 1]? = some (pf Z w (partner (firsts Z w partner)[m])) :=
  bword_pair Z w hpart m.val m.isLt

/-- **The pair records are admissible.** -/
theorem pair_good (LG : ∀ t, LabelledGroup (F t)) (Φ : Fin (firsts Z w partner).length → ℕ → ℕ → ℂ)
    (hΦalg : ∀ m i j, IsAlgebraic ℚ (Φ m i j))
    (hΦhom : ∀ (m : Fin (firsts Z w partner).length) (a a' : SpinIdx Z.S' (bword Z w partner)),
      Φ m ((idxList a).getD (2 * (m : ℕ)) 0) ((idxList a).getD (2 * (m : ℕ) + 1) 0) ≠ 0 →
      Φ m ((idxList a').getD (2 * (m : ℕ)) 0) ((idxList a').getD (2 * (m : ℕ) + 1) 0) ≠ 0 →
      parL (bword Z w partner) (idxList a) (2 * m) + parL (bword Z w partner) (idxList a) (2 * m + 1) =
        parL (bword Z w partner) (idxList a') (2 * m) +
          parL (bword Z w partner) (idxList a') (2 * m + 1))
    (z0 : SpinIdx Z.S' (bword Z w partner)) (m : Fin (firsts Z w partner).length) :
    RecGood (slotPaired Z) (slotG Z LG) (Z.refinement.factorWord w) (pairRec Z w partner Φ m) := by
  have hs := unlab_first Z w m
  have hps := (hpart _ hs).1
  obtain ⟨hb0, hb1⟩ := bword_pf Z w hpart m
  refine ⟨fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, fun ℓ ℓ' hv hv' h1 h2 => ?_, ?_, ?_⟩
  · have hℓ' : ℓ ∈ indexLists Z.S'
        [pf Z w (firsts Z w partner)[m], pf Z w (partner (firsts Z w partner)[m])] := hℓ
    show IsAlgebraic ℚ (ite _ _ _)
    rw [ite_of hℓ']; exact hΦalg _ _ _
  · have hℓ' : ℓ ∉ indexLists Z.S'
        [pf Z w (firsts Z w partner)[m], pf Z w (partner (firsts Z w partner)[m])] := hℓ
    show ite _ _ _ = (0 : ℂ)
    rw [ite_of_not hℓ']
  · obtain ⟨c, rfl⟩ := Doubling.exists_idxList _ ℓ hv
    obtain ⟨c', rfl⟩ := Doubling.exists_idxList _ ℓ' hv'
    rw [Doubling.sum_letterParities, Doubling.sum_letterParities]
    change (ite _ _ _ : ℂ) ≠ 0 at h1 h2
    have hc : idxList c ∈ indexLists Z.S'
        [pf Z w (firsts Z w partner)[m], pf Z w (partner (firsts Z w partner)[m])] := idxList_mem c
    have hc' : idxList c' ∈ indexLists Z.S'
        [pf Z w (firsts Z w partner)[m], pf Z w (partner (firsts Z w partner)[m])] :=
      idxList_mem c'
    rw [ite_of hc] at h1
    rw [ite_of hc'] at h2
    obtain ⟨a, ha0, ha1⟩ := exists_pair_entry _ z0 (2 * m.val) hb0 hb1 c.1.isLt c.2.1.isLt
    obtain ⟨a', ha0', ha1'⟩ := exists_pair_entry _ z0 (2 * m.val) hb0 hb1 c'.1.isLt c'.2.1.isLt
    have key := hΦhom m a a' (by rw [ha0, ha1]; exact h1) (by rw [ha0', ha1']; exact h2)
    rw [parL_of_getElem? hb0, parL_of_getElem? hb1, parL_of_getElem? hb0,
      parL_of_getElem? hb1, ha0, ha1, ha0', ha1'] at key
    change Z.S'.parity _ c.1.val + (Z.S'.parity _ c.2.1.val + 0) =
      Z.S'.parity _ c'.1.val + (Z.S'.parity _ c'.2.1.val + 0)
    rw [add_zero, add_zero]
    exact key
  · show [bpos Z w _, bpos Z w _].map _ = _
    rw [← fw_eq Z w]
    simp only [List.map_cons, List.map_nil, fw_bpos]
    rfl
  · exact Or.inr (Or.inl ⟨_, _, rfl, slotPaired_slot Z _ _ hs, slotPaired_slot Z _ _ hps⟩)

/-- **The rest record is admissible.** -/
theorem rest_good (LG : ∀ t, LabelledGroup (F t)) (hn : ∀ q : Fin w.length, 0 < S.spin w[q])
    (hqe : QueerEq Z w partner) {ψ : SpinIdx S w → ℂ} (hψ : ψ ≠ 0)
    (hlab : ∀ h : (q : Fin w.length) → (LG w[q]).D,
      ModulusZeroOrNorm ψ (List.ofFn fun q => embedAt w q ((LG w[q]).u (h q))).prod)
    (Φ : Fin (firsts Z w partner).length → ℕ → ℕ → ℂ) (χ : SpinIdx Z.S' (rword Z w partner) → ℂ)
    (hprod : ProdForm (firsts Z w partner).length (bword Z w partner)
      (blockT Z (blockOrder Z w partner) w *ᵥ ψ) Φ χ)
    (hJ : ∀ (m : Fin (firsts Z w partner).length) (c c' : Gen), pairCs Z w partner m = [c, c'] →
      ∃ μ : ℂ, μ * μ = 1 ∧
        (Complex.I • (embedH (rword Z w partner) c.1 1 c.2 *
          embedH (rword Z w partner) c'.1 1 c'.2)) *ᵥ χ = μ • χ)
    (χ' : SpinIdx Z.S' (rword Z w partner) → ℂ) (lam : ℂ) (hlam : lam ≠ 0) (hχ' : χ' = lam • χ)
    (hχalg : ∀ b, IsAlgebraic ℚ (χ' b)) (hχhom : ∀ b b', χ' b ≠ 0 → χ' b' ≠ 0 → tot b = tot b') :
    RecGood (slotPaired Z) (slotG Z LG) (Z.refinement.factorWord w) (restRec Z w partner χ') := by
  have hχ0hom : ∀ b b', χ b ≠ 0 → χ b' ≠ 0 → tot b = tot b' := by
    intro b b' hb hb'
    refine hχhom b b' ?_ ?_ <;> rw [hχ', Pi.smul_apply, smul_eq_mul] <;> exact mul_ne_zero hlam ‹_›
  refine ⟨fun ℓ hℓ => ?_, fun ℓ hℓ => sumIdx_zero _ _ hℓ, fun ℓ ℓ' hv hv' h1 h2 => ?_, ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := exists_of_mem hℓ
    rw [restRec_coeff]; exact hχalg b
  · obtain ⟨b, rfl⟩ := Doubling.exists_idxList _ ℓ hv
    obtain ⟨b', rfl⟩ := Doubling.exists_idxList _ ℓ' hv'
    rw [Doubling.sum_letterParities, Doubling.sum_letterParities]
    rw [restRec_coeff] at h1 h2
    exact hχhom b b' h1 h2
  · show (restPos Z w partner).map _ = (rword Z w partner).map some
    rw [← fw_eq Z w]
    exact restPos_fit Z w hpart
  · refine Or.inr (Or.inr ⟨rword_unpaired Z w hpart hn, fun g => ?_⟩)
    have hvec : (fun a : SpinIdx Z.S' (restRec Z w partner χ').sites =>
        (restRec Z w partner χ').coeff (idxList a)) = lam • χ := by
      funext a
      rw [restRec_coeff, hχ']
    rw [hvec]
    show ModulusZeroOrNorm (lam • χ) (List.ofFn fun p : Fin (rword Z w partner).length =>
      embedAt (rword Z w partner) p ((slotG Z LG (rword Z w partner)[p]
        (rword_unpaired Z w hpart hn _ (List.getElem_mem p.isLt))).u (g p))).prod
    apply modulus_vec_smul
    refine rest_modulus Z w hpart hn hqe LG hψ hlab Φ χ hprod hχ0hom hJ _ (fun q => ?_)
      (fun p hp => ?_)
    · obtain ⟨x, hx⟩ := slotG_rslot Z LG
        (f := (rword Z w partner)[(⟨q.val, rword_lt Z w hpart q⟩ : Fin _)])
        (rword_unpaired Z w hpart hn _ (List.getElem_mem _)) w[q] (rtyp Z w hpart q).symm (hn q)
        (g ⟨q.val, rword_lt Z w hpart q⟩)
      refine ⟨x, ?_⟩
      exact (congrArg (embedAt (rword Z w partner) ⟨q.val, rword_lt Z w hpart q⟩) hx).trans
        (Erg_eq (rtyp Z w hpart q) _).symm
    · have := slotG_pad Z LG (f := (rword Z w partner)[p])
        (rword_unpaired Z w hpart hn _ (List.getElem_mem _))
        (rword_pad Z w hpart p.val p.isLt hp) (g p)
      exact (congrArg (embedAt (rword Z w partner) p) this).trans (embedAt_one _ _)

omit hpart in
/-- The letters of an assignment at a pair of slot positions form a valid index list. -/
theorem letters_valid {x : Assignment (Z.refinement.factorWord w)} {y : SpinIdx Z.S' (fw Z w)}
    (hl : ∀ p, letterAt x p = (idxList y).getD p 0) (s s' : Slot F w) :
    [letterAt x (bpos Z w s), letterAt x (bpos Z w s')] ∈ indexLists Z.S' [pf Z w s, pf Z w s'] := by
  have hy0 := (Factor.mem_validLists _ _).mp (idxList_mem y)
  have hlt : ∀ s : Slot F w, letterAt x (bpos Z w s) < Z.S'.spin (pf Z w s) := by
    intro s
    have hbl := bpos_lt Z w s
    have hfw : (fw Z w)[bpos Z w s] = pf Z w s := by
      have := fw_bpos Z w s
      rw [List.getElem?_eq_getElem hbl] at this
      exact Option.some.inj this
    rw [hl, List.getD_eq_getElem _ _ (by rw [hy0.1]; exact hbl), ← hfw]
    exact hy0.2 _ (by rw [hy0.1]; exact hbl) hbl
  rw [Factor.mem_validLists]
  refine ⟨rfl, fun j hj _ => ?_⟩
  rcases j with _ | _ | j
  · exact hlt s
  · exact hlt s'
  · simp at hj

/-- **The law of a nonzero block.** -/
theorem block_law (cf : List ℕ → L.K) (Φ : Fin (firsts Z w partner).length → ℕ → ℕ → ℂ)
    (χ : SpinIdx Z.S' (rword Z w partner) → ℂ)
    (hprod : ProdForm (firsts Z w partner).length (bword Z w partner)
      (blockT Z (blockOrder Z w partner) w *ᵥ fun a : SpinIdx S w => L.complexEmbedding (cf (idxList a)))
      Φ χ)
    (x : Assignment (Z.refinement.factorWord w)) :
    ∑ ℓ ∈ indexLists S w, L.complexEmbedding (cf ℓ) *
        Z.refinement.transport w ℓ (List.ofFn fun i => (x i).val) =
      1 * (sgn ℂ (koszulExponent x (blockOrder Z w partner)) *
        ((List.ofFn (pairRec Z w partner Φ) ++ [restRec Z w partner χ]).map
          fun r => r.coeff (r.pos.map (letterAt x))).prod) := by
  set ψ : SpinIdx S w → ℂ := fun a => L.complexEmbedding (cf (idxList a)) with hψdef
  have hπ := blockOrder_perm Z w hpart
  set T := blockT Z (blockOrder Z w partner) w with hT
  have hmem : lettersOf x ∈ Factor.validLists (fw Z w) := by rw [fw_eq]; exact lettersOf_mem x
  obtain ⟨y, hy⟩ := exists_of_mem hmem
  have hl : ∀ p, letterAt x p = (idxList y).getD p 0 := fun p => by rw [hy, getD_lettersOf]
  obtain ⟨z, hz⟩ := exists_unrelI hπ y
  have hzl : idxList z = relabelLetters (blockOrder Z w partner) (idxList y) := by
    rw [← rel_unrelI hπ z, hz]
  have hlhs : ∑ ℓ ∈ indexLists S w, L.complexEmbedding (cf ℓ) *
        Z.refinement.transport w ℓ (List.ofFn fun i => (x i).val) =
      (transportMat Z w *ᵥ ψ) y := by
    rw [sum_indexLists, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (List.ofFn fun i => (x i).val) = idxList y from hy.symm, transport_eq_mat, mul_comm]
  have hΨz : (T *ᵥ ψ) z = kzSign (blockOrder Z w partner) (fw Z w) y *
      (transportMat Z w *ᵥ ψ) y := by
    rw [hT, blockT, ← mulVec_mulVec, reorderMat_apply_vec hπ, hz]
  have hV : (transportMat Z w *ᵥ ψ) y =
      kzSign (blockOrder Z w partner) (fw Z w) y * (T *ᵥ ψ) z := by
    rw [hΨz, ← mul_assoc, kzSign_mul_self, one_mul]
  have hsgn : sgn ℂ (koszulExponent x (blockOrder Z w partner)) =
      kzSign (blockOrder Z w partner) (fw Z w) y := by
    rw [koszulExponent_eq_kz, parityAt_eq]
    unfold kzSign
    have : parL (Z.refinement.factorWord w) (lettersOf x) = parL (fw Z w) (idxList y) := by
      rw [hy, fw_eq]
    rw [this]
    rfl
  have hpair : ∀ m : Fin (firsts Z w partner).length,
      (pairRec Z w partner Φ m).coeff ((pairRec Z w partner Φ m).pos.map (letterAt x)) =
        Φ m ((idxList z).getD (2 * (m : ℕ)) 0) ((idxList z).getD (2 * (m : ℕ) + 1) 0) := by
    intro m
    obtain ⟨hb0, hb1⟩ := blockOrder_pair Z w m.val m.isLt
    have hvalid := letters_valid Z w hl (firsts Z w partner)[m] (partner (firsts Z w partner)[m])
    show (ite (List.map (letterAt x) [bpos Z w (firsts Z w partner)[m],
        bpos Z w (partner (firsts Z w partner)[m])] ∈ indexLists Z.S'
          [pf Z w (firsts Z w partner)[m], pf Z w (partner (firsts Z w partner)[m])]) _ _ : ℂ) = _
    simp only [List.map_cons, List.map_nil]
    rw [ite_of hvalid]
    show Φ m (List.getD (List.map (letterAt x) [bpos Z w (firsts Z w partner)[m],
        bpos Z w (partner (firsts Z w partner)[m])]) 0 0)
      (List.getD (List.map (letterAt x) [bpos Z w (firsts Z w partner)[m],
        bpos Z w (partner (firsts Z w partner)[m])]) 1 0) = _
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, hl, hzl,
      getD_relabel hb0, getD_relabel hb1]
    rfl
  have hrest : (restRec Z w partner χ).coeff ((restRec Z w partner χ).pos.map (letterAt x)) =
      χ (restIdx (firsts Z w partner).length (bword Z w partner) z) := by
    have e : (restPos Z w partner).map (letterAt x) =
        idxList (restIdx (firsts Z w partner).length (bword Z w partner) z) := by
      rw [idxList_restIdx, hzl, relabelLetters, ← List.map_drop, blockOrder,
        List.drop_left' (length_pairPos Z w)]
      exact List.map_congr_left fun p _ => hl p
    show (restRec Z w partner χ).coeff ((restPos Z w partner).map (letterAt x)) = _
    rw [e]
    exact restRec_coeff Z w partner χ _
  rw [hlhs, hV, hsgn, hprod z, List.map_append, List.prod_append, List.map_ofFn,
    List.prod_ofFn, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hrest]
  simp only [Function.comp_apply, hpair]
  ring

/-- **The records of a nonzero block.** -/
theorem block_recs (LG : ∀ t, LabelledGroup (F t)) (cf : List ℕ → L.K)
    (hψ : (fun a : SpinIdx S w => L.complexEmbedding (cf (idxList a))) ≠ 0)
    (hhom : ∀ a b : SpinIdx S w, cf (idxList a) ≠ 0 → cf (idxList b) ≠ 0 → tot a = tot b)
    (hlab : ∀ h : (q : Fin w.length) → (LG w[q]).D,
      ModulusZeroOrNorm (fun a : SpinIdx S w => L.complexEmbedding (cf (idxList a)))
        (List.ofFn fun q => embedAt w q ((LG w[q]).u (h q))).prod)
    (Pf : Slot F w → Matrix (SpinIdx S w) (SpinIdx S w) ℂ)
    (hPf : ∀ s : Slot F w, Unlab (F w[s.1]) s.2 →
      IsPairProjection F w s (partner s) (Pf s) ∧
        Pf s *ᵥ (fun a : SpinIdx S w => L.complexEmbedding (cf (idxList a))) =
          fun a : SpinIdx S w => L.complexEmbedding (cf (idxList a))) :
    ∃ recs : List (SpinRec Z.S'),
      (∀ r ∈ recs, RecGood (slotPaired Z) (slotG Z LG) (Z.refinement.factorWord w) r) ∧
      (recs.flatMap SpinRec.pos).Nodup ∧
      (∀ p, p ∈ recs.flatMap SpinRec.pos ↔ p < (Z.refinement.factorWord w).length) ∧
      ∀ x : Assignment (Z.refinement.factorWord w),
        ∑ ℓ ∈ indexLists S w, L.complexEmbedding (cf ℓ) *
            Z.refinement.transport w ℓ (List.ofFn fun i => (x i).val) =
          1 * (sgn ℂ (koszulExponent x (recs.flatMap SpinRec.pos)) *
            (recs.map fun r => r.coeff (r.pos.map (letterAt x))).prod) := by
  set ψ : SpinIdx S w → ℂ := fun a => L.complexEmbedding (cf (idxList a)) with hψdef
  have hn : ∀ q : Fin w.length, 0 < S.spin w[q] := fun q => pos_spin_of_ne hψ q
  obtain ⟨hqe, Φ, χ, hprod, hJ⟩ := block_split Z w hpart hψ hn Pf hPf
  have hπ := blockOrder_perm Z w hpart
  obtain ⟨hT1, -⟩ := blockT_unitary Z hπ
  set T := blockT Z (blockOrder Z w partner) w with hT
  have hΨ : T *ᵥ ψ ≠ 0 := by
    intro e; apply hψ
    have : ψ = Tᴴ *ᵥ (T *ᵥ ψ) := by rw [mulVec_mulVec, hT1, one_mulVec]
    rw [this, e, mulVec_zero]
  have hΨalg : ∀ z, IsAlgebraic ℚ ((T *ᵥ ψ) z) := fun z =>
    alg_sum _ _ fun a _ => alg_mul (blockT_alg Z w z a) (alg_emb L _)
  have hψhom : ∀ a b, ψ a ≠ 0 → ψ b ≠ 0 → tot a = tot b := fun a b ha hb =>
    hhom a b (fun h => ha (by simp [ψ, h])) (fun h => hb (by simp [ψ, h]))
  have hΨhom : ∀ z z', (T *ᵥ ψ) z ≠ 0 → (T *ᵥ ψ) z' ≠ 0 → tot z = tot z' := by
    intro z z' hz hz'
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f := fun a => T z a * ψ a) hz
    obtain ⟨a', -, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f := fun a => T z' a * ψ a) hz'
    rw [tot_of_blockT Z hπ (left_ne_zero_of_mul ha), tot_of_blockT Z hπ (left_ne_zero_of_mul ha'),
      hψhom a a' (right_ne_zero_of_mul ha) (right_ne_zero_of_mul ha')]
  obtain ⟨Φ', χ', lam, hlam, hχ', hprod', hΦalg, hχalg, hχhom, hΦhom⟩ :=
    prod_normal _ _ (bword_len Z w hpart) (T *ᵥ ψ) Φ χ hprod hΨ hΨalg hΨhom
  obtain ⟨z0, -⟩ := Function.ne_iff.mp hΨ
  refine ⟨List.ofFn (pairRec Z w partner Φ') ++ [restRec Z w partner χ'], ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [List.mem_append, List.mem_ofFn, List.mem_singleton] at hr
    rcases hr with ⟨m, rfl⟩ | rfl
    · exact pair_good Z w hpart LG Φ' hΦalg hΦhom z0 m
    · exact rest_good Z w hpart LG hn hqe hψ hlab Φ χ hprod hJ χ' lam hlam hχ' hχalg hχhom
  · rw [flatMap_recs]
    exact hπ.nodup_iff.mpr List.nodup_range
  · intro p
    rw [flatMap_recs, ← fw_eq Z w, hπ.mem_iff, List.mem_range]
  · intro x
    rw [flatMap_recs]
    exact block_law Z w hpart cf Φ' χ' hprod' x

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
