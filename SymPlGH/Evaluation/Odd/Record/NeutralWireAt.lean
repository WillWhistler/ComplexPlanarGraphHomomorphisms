module

public import SymPlGH.Evaluation.Odd.Record.NeutralKeysAt
public import SymPlGH.Evaluation.Odd.Record.NeutralBlockAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerJoinAt
public import SymPlGH.Evaluation.Odd.Record.TransportUnbend

/-!
# The opened neutral representation at a member

Lemma 15.24 (neutral left multiplication by a tensor moves the unconsumed factors past the intervening letters
by the symmetry and multiplies at the designated positions, for a reordered neutral list without forming a reordered
physical word).

At a member `C` of the phase calculation over an abstract action, a map `z : H_{W₁} → H_{I W₂}` acts on the neutral
values of `I` by left multiplication, the leaving wires `W₂` carried past `I` by the symmetry:
`nact z = (m_I ⊗ 1_{W₂}) ∘ (1_I ⊗ σ_{W₂,I}) ∘ (z ⊗ 1_I)` on words of read pieces (`PhaseComp.nWire`).

* `PhaseComp.nwireMor`, `PhaseComp.ω_nwireMor`: the structural part `(m_I ⊗ 1_{W₂}) ∘ (1_I ⊗ σ_{W₂,I})` and its fibre
  image; `PhaseComp.nwN`, `PhaseComp.ω_nwN`: the action of an actual map and its fibre image
  `((i, w₂), (w₁, j)) ↦ (-1)^{|w₂| |j|} ∑_a m(i; a, j) Z((a, w₂), w₁)`.
* `PhaseComp.nWire_laws`: **the laws of the opened neutral representation** (`PhaseComp.NeutralWire.Laws`): with no
  wires it is the left multiplication of the word product, and on `I₁ I₂` the action of `(1 ⊗ g) z₁` is the action of
  `z₁` on `I₁`, the read wires crossing the cut leaving it, followed by the action of `g` on `I₂`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx SiteIdx siteParity sgn)
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

variable (C) in
/-- A map whose target word is rewritten along an equality of words. -/
def NMor.castTgt {W X X' : List (Fin V.pieces)} (h : X = X') (f : C.NMor W X) : C.NMor W X' := h ▸ f

/-- The fibre reading of a map whose target word is rewritten along an equality of words. -/
theorem NMor.ω_castTgt {W X X' : List (Fin V.pieces)} (h : X = X') (f : C.NMor W X) :
    (NMor.castTgt C h f).ω =
      f.ω.submatrix (cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity)) h.symm)) _root_.id := by
  subst h
  rfl

/-- The map whose target word is rewritten has the rewritten value. -/
theorem NMor.heq_castTgt {W X X' : List (Fin V.pieces)} (h : X = X') (f : C.NMor W X) :
    HEq (NMor.castTgt C h f).1 f.1 := by
  subst h
  rfl

/-- The zero maps on equal words are heterogeneously equal. -/
alias heq_zero_omap := SymPlGH.Evaluation.Odd.Record.RecordDatum.heq_zero

/-! ## The structural part -/

variable (C) in
/-- **The structural part of the left multiplication with leaving wires**: `(m_I ⊗ 1_{W₂}) ∘ (1_I ⊗ σ_{W₂,I})`. -/
def nwireMor (I W₂ : List (Fin V.pieces)) : C.NMor (I ++ (W₂ ++ I)) (I ++ W₂) :=
  (NMor.castSrc C (List.append_assoc I I W₂).symm ((NMor.wordMul C I).tensor (NMor.id C W₂))).comp
    ((NMor.id C I).tensor (NMor.moveBlock C W₂ I))

/-- **The structural part in the fibre**: `((i, w₂), (a, (b, c))) ↦ [w₂ = b] (-1)^{|b| |c|} m(i; a, c)`. -/
theorem ω_nwireMor (I W₂ : List (Fin V.pieces)) (hI : C.LiveWord I) (hW₂ : C.LiveWord W₂)
    (i a c : WordSiteIdx (pieceSites V.spin V.parity) I) (w₂ b : WordSiteIdx (pieceSites V.spin V.parity) W₂) :
    (nwireMor C I W₂).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (i, w₂))
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I (W₂ ++ I)).symm (a,
          (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₂ I).symm (b, c))) =
      if w₂ = b then sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) b *
        Overlap.wordParity (pieceSites V.spin V.parity) c) * VerificationData.mulVal I i a c else 0 := by
  have hM : ∀ (u₁ u₂ : WordSiteIdx (pieceSites V.spin V.parity) I) (u₃ : WordSiteIdx (pieceSites V.spin V.parity) W₂),
      (NMor.castSrc C (List.append_assoc I I W₂).symm ((NMor.wordMul C I).tensor (NMor.id C W₂))).ω
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (i, w₂))
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I (I ++ W₂)).symm (u₁,
          (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (u₂, u₃))) =
        VerificationData.mulVal I i u₁ u₂ * (if w₂ = u₃ then 1 else 0) := by
    intro u₁ u₂ u₃
    rw [NMor.ω_castSrc, Matrix.submatrix_apply, _root_.id, cast_site_assoc, NMor.ω_tensor, NMor.ω_wordMul_eq I hI,
      NMor.ω_id W₂ hW₂]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
      VerificationData.wordMulMat, Matrix.of_apply, Matrix.one_apply]
  have hN : ∀ (u₁ u₂ : WordSiteIdx (pieceSites V.spin V.parity) I) (u₃ : WordSiteIdx (pieceSites V.spin V.parity) W₂),
      ((NMor.id C I).tensor (NMor.moveBlock C W₂ I)).ω
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I (I ++ W₂)).symm (u₁,
          (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (u₂, u₃)))
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I (W₂ ++ I)).symm (a,
          (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₂ I).symm (b, c))) =
        (if u₁ = a then 1 else 0) * (if u₂ = c ∧ u₃ = b then sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) b *
          Overlap.wordParity (pieceSites V.spin V.parity) c) else 0) := by
    intro u₁ u₂ u₃
    rw [NMor.ω_tensor, NMor.ω_id I hI]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, Matrix.one_apply]
    rw [NMor.ω_moveBlock W₂ hW₂ I hI]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  rw [nwireMor, NMor.ω_comp, Matrix.mul_apply]
  simp only [sum_site_append, hM, hN]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, ite_and]
  rw [Finset.sum_eq_single a (fun t _ ht => by simp [ht]) (by simp),
    Finset.sum_eq_single c (fun t _ ht => by simp [ht]) (by simp)]
  simp only [ite_true, Finset.sum_ite_eq', Finset.mem_univ]
  split_ifs <;> ring

/-! ## The opened representation -/

/-- Reassociation of the neutral words of `(I ++ W₂) ++ I`. -/
theorem nw_wire_eq (I W₂ : List (Fin V.pieces)) : A.nw (I ++ W₂) ++ A.nw I = A.nw (I ++ (W₂ ++ I)) := by
  rw [← A.nw_append, List.append_assoc]

open scoped Classical in
variable (C) in
/-- **The left multiplication with leaving wires** on a word of read pieces: `z ↦ (m_I ⊗ 1_{W₂}) (1_I ⊗ σ_{W₂,I})
(z ⊗ 1_I)`; zero when `I W₂` has a piece not read at the member. -/
def nwireFun (W₁ I W₂ : List (Fin V.pieces)) (z : R.OMap (A.nw W₁) (A.nw (I ++ W₂))) :
    R.OMap (A.nw W₁ ++ A.nw I) (A.nw I ++ A.nw W₂) :=
  if C.LiveWord (I ++ W₂) then
    ocast R rfl (A.nw_append I W₂)
      (ocomp laws (nwireMor C I W₂).1 (ocast R rfl (nw_wire_eq I W₂) (otensor laws z (NMor.id C I).1)))
  else 0

/-- At a live word the opened wire function is the transported wire map. -/
theorem nwireFun_of_live {W₁ I W₂ : List (Fin V.pieces)} (h : C.LiveWord (I ++ W₂))
    (z : R.OMap (A.nw W₁) (A.nw (I ++ W₂))) :
    nwireFun C W₁ I W₂ z = ocast R rfl (A.nw_append I W₂)
      (ocomp laws (nwireMor C I W₂).1 (ocast R rfl (nw_wire_eq I W₂) (otensor laws z (NMor.id C I).1))) := by
  classical
  unfold nwireFun
  rw [ite_eq_left h]

/-- At a word that is not live the opened wire function is zero. -/
theorem nwireFun_of_not_live {W₁ I W₂ : List (Fin V.pieces)} (h : ¬ C.LiveWord (I ++ W₂))
    (z : R.OMap (A.nw W₁) (A.nw (I ++ W₂))) : nwireFun C W₁ I W₂ z = 0 := by
  classical
  unfold nwireFun
  rw [ite_eq_right h]

variable (C) in
/-- **The opened neutral representation at the member** (Section 15): the left multiplication with leaving wires. -/
def nWire : C.NeutralWire where
  nact W₁ I W₂ :=
    { toFun := nwireFun C W₁ I W₂
      map_add' := fun z z' => by
        by_cases h : C.LiveWord (I ++ W₂)
        · rw [nwireFun_of_live h, nwireFun_of_live h, nwireFun_of_live h, otensor_add_left, ocast_add,
            ocomp_add_right, ocast_add]
        · rw [nwireFun_of_not_live h, nwireFun_of_not_live h, nwireFun_of_not_live h, add_zero]
      map_smul' := fun c z => by
        by_cases h : C.LiveWord (I ++ W₂)
        · rw [nwireFun_of_live h, nwireFun_of_live h, otensor_smul_left, ocast_smul, ocomp_smul_right,
            ocast_smul]
          rfl
        · rw [nwireFun_of_not_live h, nwireFun_of_not_live h, smul_zero] }

/-- The neutral action of the opened wire is the opened wire function. -/
theorem nWire_nact (W₁ I W₂ : List (Fin V.pieces)) (z : R.OMap (A.nw W₁) (A.nw (I ++ W₂))) :
    (nWire C).nact W₁ I W₂ z = nwireFun C W₁ I W₂ z := rfl

variable (C) in
/-- **The action of an actual map with leaving wires** as an actual map: `(m_I ⊗ 1_{W₂}) (1_I ⊗ σ_{W₂,I})
(Z ⊗ 1_I)`. -/
def nwN {W₁ I W₂ : List (Fin V.pieces)} (Z : C.NMor W₁ (I ++ W₂)) : C.NMor (W₁ ++ I) (I ++ W₂) :=
  (NMor.castSrc C (List.append_assoc I W₂ I) (nwireMor C I W₂)).comp (Z.tensor (NMor.id C I))

/-- On a word of read pieces the opened representation of an actual map is the action `nwN`. -/
theorem nwireFun_eq_nwN {W₁ I W₂ : List (Fin V.pieces)} (h : C.LiveWord (I ++ W₂)) (Z : C.NMor W₁ (I ++ W₂)) :
    HEq (nwireFun C W₁ I W₂ Z.1) (nwN C Z).1 := by
  rw [nwireFun_of_live h]
  refine (heq_ocast _ _ _).trans ?_
  show HEq _ (ocomp laws (NMor.castSrc C (List.append_assoc I W₂ I) (nwireMor C I W₂)).1
    (Z.tensor (NMor.id C I)).1)
  refine heq_ocomp (A.nw_append W₁ I).symm (congrArg A.nw (List.append_assoc I W₂ I).symm) rfl
    (NMor.heq_castSrc _ _).symm ?_
  exact (heq_ocast _ _ _).trans (heq_ocast _ _ _).symm

/-- **The action of an actual map in the fibre**: `((i, w₂), (w₁, j)) ↦ (-1)^{|w₂| |j|} ∑_a m(i; a, j) Z((a, w₂), w₁)`,
on words of read pieces. -/
theorem ω_nwN {W₁ I W₂ : List (Fin V.pieces)} (hI : C.LiveWord I) (hW₂ : C.LiveWord W₂) (Z : C.NMor W₁ (I ++ W₂))
    (i j : WordSiteIdx (pieceSites V.spin V.parity) I) (w₂ : WordSiteIdx (pieceSites V.spin V.parity) W₂)
    (w₁ : WordSiteIdx (pieceSites V.spin V.parity) W₁) :
    (nwN C Z).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (i, w₂))
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ I).symm (w₁, j)) =
      sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) w₂ * Overlap.wordParity (pieceSites V.spin V.parity) j) *
        ∑ a, VerificationData.mulVal I i a j *
          Z.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (a, w₂)) w₁ := by
  have hT : ∀ (a : WordSiteIdx (pieceSites V.spin V.parity) I) (b : WordSiteIdx (pieceSites V.spin V.parity) W₂)
      (c : WordSiteIdx (pieceSites V.spin V.parity) I),
      (Z.tensor (NMor.id C I)).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (I ++ W₂) I).symm
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (a, b), c))
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ I).symm (w₁, j)) =
        Z.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (a, b)) w₁ *
          (if c = j then 1 else 0) := by
    intro a b c
    rw [NMor.ω_tensor, NMor.ω_id I hI]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, Matrix.one_apply]
  have hS : ∀ (a : WordSiteIdx (pieceSites V.spin V.parity) I) (b : WordSiteIdx (pieceSites V.spin V.parity) W₂)
      (c : WordSiteIdx (pieceSites V.spin V.parity) I),
      (NMor.castSrc C (List.append_assoc I W₂ I) (nwireMor C I W₂)).ω
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (i, w₂))
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (I ++ W₂) I).symm
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (a, b), c)) =
        if w₂ = b then sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) b *
          Overlap.wordParity (pieceSites V.spin V.parity) c) * VerificationData.mulVal I i a c else 0 := by
    intro a b c
    rw [NMor.ω_castSrc, Matrix.submatrix_apply, _root_.id, cast_site_assoc_symm, ω_nwireMor I W₂ hI hW₂]
  have e1 : (nwN C Z).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (i, w₂))
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ I).symm (w₁, j)) =
      ∑ a : WordSiteIdx (pieceSites V.spin V.parity) I, ∑ b : WordSiteIdx (pieceSites V.spin V.parity) W₂,
        ∑ c : WordSiteIdx (pieceSites V.spin V.parity) I,
          (NMor.castSrc C (List.append_assoc I W₂ I) (nwireMor C I W₂)).ω
              ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (i, w₂))
            ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (I ++ W₂) I).symm
              ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (a, b), c)) *
          (Z.tensor (NMor.id C I)).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (I ++ W₂) I).symm
              ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I W₂).symm (a, b), c))
            ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ I).symm (w₁, j)) := by
    rw [nwN, NMor.ω_comp, Matrix.mul_apply, sum_site_append, sum_site_append]
  rw [e1]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
    rw [hS a b c, hT a b c]).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single w₂ (fun b _ hb => Finset.sum_eq_zero fun c _ => by
      rw [ite_eq_right (fun h => hb h.symm), zero_mul]) (by simp),
    Finset.sum_eq_single j (fun c _ hc => by rw [ite_eq_right hc, mul_zero, mul_zero]) (by simp),
    ite_eq_left rfl, ite_eq_left rfl]
  ring

/-! ## No wires: the left multiplication of the word product -/

/-- With no leaving wires the structural part is the word product, on a word of read pieces. -/
theorem nwireMor_nil (U : List (Fin V.pieces)) (hU : C.LiveWord U) :
    nwireMor C U [] = NMor.castTgt C (List.append_nil U).symm (NMor.wordMul C U) := by
  refine NMor.ω_injective ?_
  ext y x
  obtain ⟨⟨i, ⟨⟩⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U []).symm.surjective y
  obtain ⟨⟨a, c⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U U).symm.surjective x
  have h1 := ω_nwireMor (C := C) U [] hU C.liveWord_nil i a c () ()
  refine Eq.trans h1 ?_
  rw [NMor.ω_castTgt, Matrix.submatrix_apply, _root_.id, cast_site_append_nil, NMor.ω_wordMul_eq U hU]
  simp only [ite_true, Overlap.wordParity, zero_mul, VerificationData.wordMulMat, Matrix.of_apply,
    Equiv.apply_symm_apply]
  simp [sgn]

/-- **With no wires the opened representation is the left multiplication of the word product.** -/
theorem nWire_nact_nil (hA : A.Laws) (U : List (Fin V.pieces)) (Y : R.OMap (A.nw []) (A.nw U)) :
    HEq ((nWire C).nact [] U [] (ocast R rfl (congrArg A.nw (List.append_nil U).symm) Y))
      (ocomp laws (NMor.wordMul C U).1 (ocast R (NeutralWire.nw_nil_append U) (A.nw_append U U).symm
        (otensor laws Y (NMor.id C U).1))) := by
  rw [nWire_nact]
  by_cases hU : C.LiveWord U
  · have hU' : C.LiveWord (U ++ []) := by rw [List.append_nil]; exact hU
    rw [nwireFun_of_live hU']
    refine (heq_ocast _ _ _).trans ?_
    have hm : HEq (nwireMor C U []).1 (NMor.wordMul C U).1 := by
      rw [nwireMor_nil U hU]
      exact NMor.heq_castTgt _ _
    refine heq_ocomp (NeutralWire.nw_nil_append U) rfl (congrArg A.nw (List.append_nil U)) hm ?_
    refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
    exact heq_otensor rfl (congrArg A.nw (List.append_nil U)) rfl rfl (heq_ocast _ _ _) HEq.rfl
  · have hU' : ¬ C.LiveWord (U ++ []) := by rw [List.append_nil]; exact hU
    rw [nwireFun_of_not_live hU', wordMul_eq_zero_of_not_live hA U hU, PhaseWire.ocomp_zero_left']
    exact heq_zero_omap (NeutralWire.nw_nil_append U) (by rw [A.nw_nil, List.append_nil])

/-! ## The cut law -/

/-- **Replacing identities by projections in a sequential composite**: for bimodule maps `G : x → i₁ m`, `F : m i₂ → y`
and projections `P₁`, `P₂` with `(P₁ ⊗ 1) G = G` and `F (1 ⊗ P₂) = F`,
`(1 ⊗ F) ∘ (G ⊗ 1) = (P₁ ⊗ F) ∘ (G ⊗ P₂)`. -/
theorem ocomp_oid_otensor_proj {x i₁ m i₂ y : List (Fin R.letters)} (G : R.OMap x (i₁ ++ m)) (F : R.OMap (m ++ i₂) y)
    (P₁ : R.OMap i₁ i₁) (P₂ : R.OMap i₂ i₂) (hG : R.OBimod laws G) (hF : R.OBimod laws F) (hP₁ : R.OBimod laws P₁)
    (hP₂ : R.OBimod laws P₂) (hGP : ocomp laws (otensor laws P₁ (oid laws m)) G = G)
    (hFP : ocomp laws F (otensor laws (oid laws m) P₂) = F) :
    ocomp laws (otensor laws (oid laws i₁) F) (ocast R rfl (List.append_assoc i₁ m i₂) (otensor laws G (oid laws i₂))) =
      ocomp laws (otensor laws P₁ F) (ocast R rfl (List.append_assoc i₁ m i₂) (otensor laws G P₂)) := by
  -- the projection on `i₂` is absorbed by `F`
  have e1 : otensor laws G P₂ = ocomp laws (otensor laws (oid laws (i₁ ++ m)) P₂) (otensor laws G (oid laws i₂)) := by
    rw [otensor_ocomp laws _ _ _ _ hG.2.2 hP₂.2.1, ocomp_oid_left laws _ hG.1, ocomp_oid_right]
  have e2 : ocast R (List.append_assoc i₁ m i₂) (List.append_assoc i₁ m i₂)
      (otensor laws (oid laws (i₁ ++ m)) P₂) = otensor laws (oid laws i₁) (otensor laws (oid laws m) P₂) := by
    rw [← otensor_oid_oid laws i₁ m, otensor_assoc, ocast_ocast]
    rfl
  have e3 : ocomp laws (otensor laws P₁ F) (otensor laws (oid laws i₁) (otensor laws (oid laws m) P₂)) =
      otensor laws P₁ F := by
    rw [otensor_ocomp laws _ _ _ _ (olin_oid _) hF.2.1, ocomp_oid_right, hFP]
  have hR : ocomp laws (otensor laws P₁ F) (ocast R rfl (List.append_assoc i₁ m i₂) (otensor laws G P₂)) =
      ocomp laws (otensor laws P₁ F) (ocast R rfl (List.append_assoc i₁ m i₂) (otensor laws G (oid laws i₂))) := by
    rw [e1, ocast_ocomp laws rfl (List.append_assoc i₁ m i₂) (List.append_assoc i₁ m i₂), e2, ocomp_assoc, e3]
  -- the projection on `i₁` is absorbed by `G`
  have e4 : otensor laws P₁ F = ocomp laws (otensor laws (oid laws i₁) F) (otensor laws P₁ (oid laws (m ++ i₂))) := by
    rw [otensor_ocomp laws _ _ _ _ hP₁.2.2 hF.2.1, ocomp_oid_left laws _ hP₁.1, ocomp_oid_right]
  have e5 : otensor laws P₁ (oid laws (m ++ i₂)) = ocast R (List.append_assoc i₁ m i₂) (List.append_assoc i₁ m i₂)
      (otensor laws (otensor laws P₁ (oid laws m)) (oid laws i₂)) := by
    rw [← otensor_oid_oid laws m i₂, otensor_assoc, ocast_ocast]
    rfl
  have e6 : ocomp laws (otensor laws (otensor laws P₁ (oid laws m)) (oid laws i₂)) (otensor laws G (oid laws i₂)) =
      otensor laws G (oid laws i₂) := by
    rw [otensor_ocomp laws _ _ _ _ hG.2.2 (obimod_oid laws _).2.1, hGP, ocomp_oid_right]
  rw [hR, e4, ← ocomp_assoc, e5,
    ← ocast_ocomp laws rfl (List.append_assoc i₁ m i₂) (List.append_assoc i₁ m i₂), e6]

/-- The underlying map of a target-cast neutral map is the transported map. -/
theorem NMor.castTgt_val {W X X' : List (Fin V.pieces)} (h : X = X') (f : C.NMor W X) :
    (NMor.castTgt C h f).1 = ocast R rfl (congrArg A.nw h) f.1 := by
  subst h
  rfl

/-- On a word of read pieces the opened representation of an actual map is the cast of the action `nwN`. -/
theorem nwireFun_eq_cast {W₁ I W₂ : List (Fin V.pieces)} (h : C.LiveWord (I ++ W₂)) (Z : C.NMor W₁ (I ++ W₂)) :
    nwireFun C W₁ I W₂ Z.1 = ocast R (A.nw_append W₁ I) (A.nw_append I W₂) (nwN C Z).1 :=
  eq_of_heq ((nwireFun_eq_nwN h Z).trans (heq_ocast _ _ _).symm)

/-- **An actual map into `I M` is fixed by the identity of `I` on the left factor.** -/
theorem id_otensor_oid_ocomp_actual (hA : A.Laws) {X I M : List (Fin V.pieces)} {f : R.OMap (A.nw X) (A.nw (I ++ M))}
    (hf : f ∈ C.actual X (I ++ M)) :
    ocomp laws (otensor laws (NMor.id C I).1 (oid laws (A.nw M))) (ocast R rfl (A.nw_append I M) f) =
      ocast R rfl (A.nw_append I M) f := by
  have hi := C.actual_bimodule _ (NMor.id C I).2
  have hP := hA.obimod_projWord M
  have hidem : ocomp laws (NMor.id C I).1 (NMor.id C I).1 = (NMor.id C I).1 := id_ocomp_actual hA (NMor.id C I).2
  have e1 : (NMor.id C (I ++ M)).1 = ocast R (A.nw_append I M).symm (A.nw_append I M).symm
      (otensor laws (NMor.id C I).1 (A.projWord M)) := by
    show ocut R C.comp (A.projWord (I ++ M)) = _
    rw [hA.projWord_append I M, ocut_ocast, ← otensor_ocut_left laws C.comp_central]
    rfl
  have e2 : ocast R rfl (A.nw_append I M) f =
      ocomp laws (otensor laws (NMor.id C I).1 (A.projWord M)) (ocast R rfl (A.nw_append I M) f) := by
    conv_lhs => rw [← id_ocomp_actual hA hf, e1]
    rw [ocast_ocomp laws rfl (A.nw_append I M) (A.nw_append I M), ocast_ocast]
    rfl
  rw [e2, ocomp_assoc, otensor_ocomp laws _ _ _ _ hi.2.2 (obimod_oid laws _).2.1, hidem,
    ocomp_oid_left laws _ hP.1]

/-- **The action of an actual map absorbs the identity of the word on its input.** -/
theorem nwN_ocomp_oid_otensor_id (hA : A.Laws) {W₁ I W₂ : List (Fin V.pieces)} (Z : C.NMor W₁ (I ++ W₂)) :
    ocomp laws (ocast R (A.nw_append W₁ I) (A.nw_append I W₂) (nwN C Z).1)
        (otensor laws (oid laws (A.nw W₁)) (NMor.id C I).1) =
      ocast R (A.nw_append W₁ I) (A.nw_append I W₂) (nwN C Z).1 := by
  have hi := C.actual_bimodule _ (NMor.id C I).2
  have hidem : ocomp laws (NMor.id C I).1 (NMor.id C I).1 = (NMor.id C I).1 := id_ocomp_actual hA (NMor.id C I).2
  have e1 : ocast R (A.nw_append W₁ I) (A.nw_append I W₂) (nwN C Z).1 =
      ocomp laws (ocast R (A.nw_append (I ++ W₂) I) (A.nw_append I W₂)
          (NMor.castSrc C (List.append_assoc I W₂ I) (nwireMor C I W₂)).1)
        (otensor laws Z.1 (NMor.id C I).1) := by
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans ?_
    show HEq (ocomp laws (NMor.castSrc C (List.append_assoc I W₂ I) (nwireMor C I W₂)).1
      (Z.tensor (NMor.id C I)).1) _
    exact heq_ocomp (A.nw_append W₁ I) (A.nw_append (I ++ W₂) I) (A.nw_append I W₂) (heq_ocast _ _ _).symm
      (heq_ocast _ _ _)
  rw [e1, ← ocomp_assoc, otensor_ocomp laws _ _ _ _ (olin_oid _) hi.2.1, ocomp_oid_right, hidem]

/-- The sign rearrangement of the cut law: with `g a w ≠ 0 → |w| = |a| + p₂`, the two orders of summation agree. -/
theorem sum_sign_rearrange {ι₁ ι₂ κ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ] (M₁ : ι₁ → ℂ) (M₂ : ι₂ → ℂ)
    (gF : ι₂ → κ → ℂ) (zF : ι₁ → κ → ℂ) (pa : ι₂ → ZMod 2) (pw : κ → ZMod 2) (p₂ q₁ q₂ : ZMod 2)
    (heven : ∀ a w, gF a w ≠ 0 → pw w = pa a + p₂) :
    sgn ℂ (p₂ * (q₁ + q₂)) * ∑ a₁, ∑ a₂, M₁ a₁ * M₂ a₂ * sgn ℂ (pa a₂ * q₁) * ∑ w, gF a₂ w * zF a₁ w =
      ∑ w, (sgn ℂ (p₂ * q₂) * ∑ a₂, M₂ a₂ * gF a₂ w) * (sgn ℂ (pw w * q₁) * ∑ a₁, M₁ a₁ * zF a₁ w) := by
  have hs : ∀ a w, gF a w * sgn ℂ (pw w * q₁) = gF a w * (sgn ℂ (pa a * q₁) * sgn ℂ (p₂ * q₁)) := by
    intro a w
    by_cases h : gF a w = 0
    · rw [h, zero_mul, zero_mul]
    · rw [heven a w h, ← sgn_add]
      congr 2
      ring
  have e : sgn ℂ (p₂ * (q₁ + q₂)) = sgn ℂ (p₂ * q₁) * sgn ℂ (p₂ * q₂) := by
    rw [← sgn_add]
    congr 1
    ring
  rw [e]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext a₁; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun w _ => ?_
  linear_combination (-(M₁ a₁ * M₂ a₂ * zF a₁ w * sgn ℂ (p₂ * q₂))) * hs a₂ w

/-- **The cut law of the actions in the fibre** (Section 15): on words of read pieces the action of `(1 ⊗ g) z₁` on
`I₁ I₂` is the action of `z₁` on `I₁`, the wires `W` leaving it, followed by the action of `g` on `I₂`. -/
theorem nwN_append {W₁ I₁ W I₂ W₂ : List (Fin V.pieces)} (hI₁ : C.LiveWord I₁) (hI₂ : C.LiveWord I₂)
    (hW : C.LiveWord W) (hW₂ : C.LiveWord W₂) (z₁ : C.NMor W₁ (I₁ ++ W)) (g : C.NMor W (I₂ ++ W₂)) :
    nwN C (NMor.castTgt C (List.append_assoc I₁ I₂ W₂).symm (((NMor.id C I₁).tensor g).comp z₁)) =
      NMor.castSrc C (List.append_assoc W₁ I₁ I₂).symm (NMor.castTgt C (List.append_assoc I₁ I₂ W₂).symm
        (((NMor.id C I₁).tensor (nwN C g)).comp
          (NMor.castTgt C (List.append_assoc I₁ W I₂) ((nwN C z₁).tensor (NMor.id C I₂))))) := by
  have hI : C.LiveWord (I₁ ++ I₂) := LiveWord.append hI₁ hI₂
  refine NMor.ω_injective ?_
  ext y x
  obtain ⟨⟨p, w₂⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (I₁ ++ I₂) W₂).symm.surjective y
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm.surjective p
  obtain ⟨⟨w₁, q⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ (I₁ ++ I₂)).symm.surjective x
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm.surjective q
  -- the input of the left side
  have hZ : ∀ (a₁ : WordSiteIdx (pieceSites V.spin V.parity) I₁) (a₂ : WordSiteIdx (pieceSites V.spin V.parity) I₂),
      (NMor.castTgt C (List.append_assoc I₁ I₂ W₂).symm (((NMor.id C I₁).tensor g).comp z₁)).ω
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (I₁ ++ I₂) W₂).symm
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm (a₁, a₂), w₂)) w₁ =
        ∑ w, g.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₂ W₂).symm (a₂, w₂)) w *
          z₁.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ W).symm (a₁, w)) w₁ := by
    intro a₁ a₂
    rw [NMor.ω_castTgt, Matrix.submatrix_apply, _root_.id, cast_site_assoc_symm, NMor.ω_comp, Matrix.mul_apply,
      sum_site_append]
    rw [Finset.sum_eq_single a₁]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [NMor.ω_tensor, NMor.ω_id I₁ hI₁]
      simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
        Matrix.one_apply, ite_true, one_mul]
    · intro u _ hu
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [NMor.ω_tensor, NMor.ω_id I₁ hI₁]
      simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
        Matrix.one_apply]
      rw [ite_eq_right (fun h => hu h.symm), zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- the right side as a sum over the crossing wires
  have hR : ∀ (v₁ : WordSiteIdx (pieceSites V.spin V.parity) I₁) (w : WordSiteIdx (pieceSites V.spin V.parity) W)
      (v₃ : WordSiteIdx (pieceSites V.spin V.parity) I₂),
      ((NMor.id C I₁).tensor (nwN C g)).ω
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ (I₂ ++ W₂)).symm
            (i₁, (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₂ W₂).symm (i₂, w₂)))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ (W ++ I₂)).symm
            (v₁, (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W I₂).symm (w, v₃))) *
        (NMor.castTgt C (List.append_assoc I₁ W I₂) ((nwN C z₁).tensor (NMor.id C I₂))).ω
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ (W ++ I₂)).symm
            (v₁, (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W I₂).symm (w, v₃)))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (W₁ ++ I₁) I₂).symm
            ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ I₁).symm (w₁, j₁), j₂)) =
        (if i₁ = v₁ then 1 else 0) * (if v₃ = j₂ then 1 else 0) *
          ((nwN C g).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₂ W₂).symm (i₂, w₂))
              ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W I₂).symm (w, v₃)) *
            (nwN C z₁).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ W).symm (v₁, w))
              ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ I₁).symm (w₁, j₁))) := by
    intro v₁ w v₃
    rw [NMor.ω_castTgt, Matrix.submatrix_apply, _root_.id, cast_site_assoc, NMor.ω_tensor, NMor.ω_tensor,
      NMor.ω_id I₁ hI₁, NMor.ω_id I₂ hI₂]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
      Matrix.one_apply]
    ring
  have hRR : (NMor.castSrc C (List.append_assoc W₁ I₁ I₂).symm (NMor.castTgt C (List.append_assoc I₁ I₂ W₂).symm
      (((NMor.id C I₁).tensor (nwN C g)).comp
        (NMor.castTgt C (List.append_assoc I₁ W I₂) ((nwN C z₁).tensor (NMor.id C I₂)))))).ω
      ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (I₁ ++ I₂) W₂).symm
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm (i₁, i₂), w₂))
      ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ (I₁ ++ I₂)).symm
        (w₁, (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm (j₁, j₂))) =
      ∑ w, (nwN C g).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₂ W₂).symm (i₂, w₂))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W I₂).symm (w, j₂)) *
        (nwN C z₁).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ W).symm (i₁, w))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ I₁).symm (w₁, j₁)) := by
    rw [NMor.ω_castSrc, Matrix.submatrix_apply, _root_.id, cast_site_assoc, NMor.ω_castTgt, Matrix.submatrix_apply,
      _root_.id, cast_site_assoc_symm, NMor.ω_comp, Matrix.mul_apply, sum_site_append]
    rw [Finset.sum_eq_single i₁ (fun v₁ _ hv => by
        rw [sum_site_append]
        refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun v₃ _ => ?_
        rw [hR v₁ w v₃, ite_eq_right (fun h => hv h.symm), zero_mul, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [sum_site_append]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single j₂ (fun v₃ _ hv => by rw [hR i₁ w v₃, ite_eq_right hv, mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), hR i₁ w j₂, ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
  have hLL : (nwN C (NMor.castTgt C (List.append_assoc I₁ I₂ W₂).symm (((NMor.id C I₁).tensor g).comp z₁))).ω
      ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (I₁ ++ I₂) W₂).symm
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm (i₁, i₂), w₂))
      ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W₁ (I₁ ++ I₂)).symm
        (w₁, (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ I₂).symm (j₁, j₂))) =
      sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) w₂ *
        (Overlap.wordParity (pieceSites V.spin V.parity) j₁ + Overlap.wordParity (pieceSites V.spin V.parity) j₂)) *
        ∑ a₁, ∑ a₂, VerificationData.mulVal I₁ i₁ a₁ j₁ * VerificationData.mulVal I₂ i₂ a₂ j₂ *
          sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) a₂ *
            Overlap.wordParity (pieceSites V.spin V.parity) j₁) *
          ∑ w, g.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₂ W₂).symm (a₂, w₂)) w *
            z₁.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ W).symm (a₁, w)) w₁ := by
    rw [ω_nwN hI hW₂, sum_site_append, SymPlGH.Evaluation.Odd.Record.wordParity_append
      (S := pieceSites V.spin V.parity) I₁ I₂, Equiv.apply_symm_apply]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    rw [hZ a₁ a₂, VerificationData.mulVal_append, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  rw [hLL, hRR]
  refine (Eq.trans ?_ (Finset.sum_congr rfl fun w _ => by rw [ω_nwN hI₂ hW₂, ω_nwN hI₁ hW]).symm)
  exact sum_sign_rearrange (fun a₁ => VerificationData.mulVal I₁ i₁ a₁ j₁)
    (fun a₂ => VerificationData.mulVal I₂ i₂ a₂ j₂)
    (fun a₂ w => g.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₂ W₂).symm (a₂, w₂)) w)
    (fun a₁ w => z₁.ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) I₁ W).symm (a₁, w)) w₁)
    (fun a => Overlap.wordParity (pieceSites V.spin V.parity) a)
    (fun w => Overlap.wordParity (pieceSites V.spin V.parity) w)
    _ _ _ (fun a w hne => by
      have hp := NMor.siteEven_ω g _ _ hne
      rw [SymPlGH.Evaluation.Odd.Record.wordParity_append (S := pieceSites V.spin V.parity) I₂ W₂,
        Equiv.apply_symm_apply] at hp
      exact hp.symm)

/-- **The cut law of the opened neutral representation** (Section 15): for actual `z₁ : H_{W₁} → H_{I₁ W}` and
`g : H_W → H_{I₂ W₂}` with read wires `W`, the action of `(1 ⊗ g) z₁` on `I₁ I₂` is the action of `z₁` on `I₁`, the
wires `W` leaving it, followed by the action of `g` on `I₂`. -/
theorem nWire_nact_append (hA : A.Laws) (W₁ I₁ W I₂ W₂ : List (Fin V.pieces)) (z₁ : R.OMap (A.nw W₁) (A.nw (I₁ ++ W)))
    (g : R.OMap (A.nw W) (A.nw (I₂ ++ W₂))) (hz : z₁ ∈ C.actual W₁ (I₁ ++ W)) (hg : g ∈ C.actual W (I₂ ++ W₂))
    (hW : C.LiveWord W) :
    HEq ((nWire C).nact W₁ (I₁ ++ I₂) W₂ (ocast R rfl (congrArg A.nw (List.append_assoc I₁ I₂ W₂).symm)
        (ocomp laws (PhaseWire.idTensor A I₁ g) z₁)))
      (ocomp laws (otensor laws (oid laws (A.nw I₁)) ((nWire C).nact W I₂ W₂ g))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws ((nWire C).nact W₁ I₁ W z₁) (oid laws (A.nw I₂))))) := by
  have hsrc : A.nw W₁ ++ A.nw (I₁ ++ I₂) = (A.nw W₁ ++ A.nw I₁) ++ A.nw I₂ := by
    rw [A.nw_append, List.append_assoc]
  have htgt : A.nw (I₁ ++ I₂) ++ A.nw W₂ = A.nw I₁ ++ (A.nw I₂ ++ A.nw W₂) := by
    rw [A.nw_append, List.append_assoc]
  by_cases hL : C.LiveWord ((I₁ ++ I₂) ++ W₂)
  · have hI₁ : C.LiveWord I₁ := LiveWord.left (LiveWord.left hL)
    have hI₂ : C.LiveWord I₂ := LiveWord.right (LiveWord.left hL)
    have hW₂ : C.LiveWord W₂ := LiveWord.right hL
    have h₂ : C.LiveWord (I₂ ++ W₂) := LiveWord.append hI₂ hW₂
    have h₁ : C.LiveWord (I₁ ++ W) := LiveWord.append hI₁ hW
    let z₁N : C.NMor W₁ (I₁ ++ W) := ⟨z₁, hz⟩
    let gN : C.NMor W (I₂ ++ W₂) := ⟨g, hg⟩
    have hLHS : HEq ((nWire C).nact W₁ (I₁ ++ I₂) W₂ (ocast R rfl (congrArg A.nw (List.append_assoc I₁ I₂ W₂).symm)
        (ocomp laws (PhaseWire.idTensor A I₁ g) z₁)))
        (nwN C (NMor.castTgt C (List.append_assoc I₁ I₂ W₂).symm (((NMor.id C I₁).tensor gN).comp z₁N))).1 := by
      rw [nWire_nact, show ocomp laws (PhaseWire.idTensor A I₁ g) z₁ = (((NMor.id C I₁).tensor gN).comp z₁N).1 from
        idTensor_comp_eq hA I₁ gN z₁N, ← NMor.castTgt_val]
      exact nwireFun_eq_nwN hL _
    have hGb : R.OBimod laws (ocast R (A.nw_append W₁ I₁) (A.nw_append I₁ W) (nwN C z₁N).1) :=
      obimod_ocast _ _ (C.actual_bimodule _ (nwN C z₁N).2)
    have hFb : R.OBimod laws (ocast R (A.nw_append W I₂) (A.nw_append I₂ W₂) (nwN C gN).1) :=
      obimod_ocast _ _ (C.actual_bimodule _ (nwN C gN).2)
    have hGP : ocomp laws (otensor laws (NMor.id C I₁).1 (oid laws (A.nw W)))
        (ocast R (A.nw_append W₁ I₁) (A.nw_append I₁ W) (nwN C z₁N).1) =
        ocast R (A.nw_append W₁ I₁) (A.nw_append I₁ W) (nwN C z₁N).1 := by
      have e : ∀ {x : List (Fin R.letters)} (hs : A.nw (W₁ ++ I₁) = x),
          ocomp laws (otensor laws (NMor.id C I₁).1 (oid laws (A.nw W)))
            (ocast R hs (A.nw_append I₁ W) (nwN C z₁N).1) = ocast R hs (A.nw_append I₁ W) (nwN C z₁N).1 := by
        intro x hs
        subst hs
        exact id_otensor_oid_ocomp_actual hA (nwN C z₁N).2
      exact e _
    have hRHS : HEq (ocomp laws (otensor laws (oid laws (A.nw I₁)) ((nWire C).nact W I₂ W₂ g))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws ((nWire C).nact W₁ I₁ W z₁) (oid laws (A.nw I₂)))))
        (((NMor.id C I₁).tensor (nwN C gN)).comp
          (NMor.castTgt C (List.append_assoc I₁ W I₂) ((nwN C z₁N).tensor (NMor.id C I₂)))).1 := by
      rw [nWire_nact, nWire_nact, nwireFun_eq_cast h₂ gN, nwireFun_eq_cast h₁ z₁N,
        ocomp_oid_otensor_proj _ _ _ _ hGb hFb (C.actual_bimodule _ (NMor.id C I₁).2)
          (C.actual_bimodule _ (NMor.id C I₂).2) hGP (nwN_ocomp_oid_otensor_id hA gN)]
      show HEq _ (ocomp laws ((NMor.id C I₁).tensor (nwN C gN)).1
        (NMor.castTgt C (List.append_assoc I₁ W I₂) ((nwN C z₁N).tensor (NMor.id C I₂))).1)
      refine heq_ocomp (by rw [A.nw_append, A.nw_append]) (by rw [A.nw_append, A.nw_append])
        (by rw [A.nw_append, A.nw_append]) ?_ ?_
      · refine HEq.trans ?_ (heq_ocast _ _ _).symm
        exact heq_otensor rfl rfl (A.nw_append W I₂).symm (A.nw_append I₂ W₂).symm HEq.rfl (heq_ocast _ _ _)
      · rw [NMor.castTgt_val]
        refine (heq_ocast _ _ _).trans (HEq.trans ?_ ((heq_ocast _ _ _).trans (heq_ocast _ _ _)).symm)
        exact heq_otensor (A.nw_append W₁ I₁).symm (A.nw_append I₁ W).symm rfl rfl (heq_ocast _ _ _) HEq.rfl
    refine hLHS.trans (HEq.trans ?_ hRHS.symm)
    rw [nwN_append hI₁ hI₂ hW hW₂ z₁N gN]
    exact (NMor.heq_castSrc _ _).trans (NMor.heq_castTgt _ _)
  · rw [nWire_nact, nwireFun_of_not_live hL]
    by_cases h₂ : C.LiveWord (I₂ ++ W₂)
    · have h₁ : ¬ C.LiveWord (I₁ ++ W) := fun h₁ =>
        hL (LiveWord.append (LiveWord.append (LiveWord.left h₁) (LiveWord.left h₂)) (LiveWord.right h₂))
      rw [nWire_nact W₁ I₁ W, nwireFun_of_not_live h₁, otensor_zero_left, ocast_zero, ocomp_zero_right]
      exact heq_zero_omap hsrc htgt
    · have hz0 : otensor laws (oid laws (A.nw I₁)) ((nWire C).nact W I₂ W₂ g) = 0 := by
        rw [nWire_nact, nwireFun_of_not_live h₂]
        have := otensor_smul_right (laws := laws) (0 : L.K) (oid laws (A.nw I₁))
          (0 : R.OMap (A.nw W ++ A.nw I₂) (A.nw I₂ ++ A.nw W₂))
        rw [zero_smul, zero_smul] at this
        exact this
      rw [hz0, PhaseWire.ocomp_zero_left']
      exact heq_zero_omap hsrc htgt

/-- **The laws of the opened neutral representation at the member** (Lemma 15.24; `PhaseComp.NeutralWire.Laws`). -/
theorem nWire_laws (hA : A.Laws) : (nWire C).Laws where
  nact_append W₁ I₁ W I₂ W₂ z₁ g hz hg hW := nWire_nact_append hA W₁ I₁ W I₂ W₂ z₁ g hz hg hW
  nact_nil U Y := nWire_nact_nil hA U Y

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
