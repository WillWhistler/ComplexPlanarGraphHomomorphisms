module

public import SymPlGH.Paper.Section15CentreReaderTower
public import SymPlGH.Paper.Section15CentreRefPasses
public import SymPlGH.Paper.Section15CentreWire
public import SymPlGH.Paper.Section15RefinedReaders
public import SymPlGH.Paper.Section15ExtensionBridgeWord
public import SymPlGH.Evaluation.Odd.Fine.SelfMonodromyGrades

@[expose] public section

attribute [local simp] Function.swap

/-!
# The slot projections of a fine strand flip the passage of the strand through the centre (Lemma 15.17(b))

At a component `c` of the fine opening, the grades of each passing strand pass the host in the passing slot
(`CutCrossings.projFlip_host_R`, `CutCrossings.projFlip_host_L`, from the graded monodromy of the fine cut). Read on
the openings and cut to the centre `Z`:

* `openWhiskerRight_mul_one_one'`, `openWhiskerLeft_compress`: tensor products with an identity commute with a map
  of the carrier beside them, through passages tied by it;
* `FineCut.reader_hostFlip`: **the opened slot reader of a fine strand, extended from the corner, passes the native
  passage of the strand through the host in the passing slot**;
* `FineCut.reader_centreFlip`: cut to the centre, it flips the passage `zStrand` of the strand through the centre
  against the passage `zRef` of the centre through the fine reference;
* `FineCut.reader_good`: so it is a good map at the base of the centre tower.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Generic

variable {X Y Z T T' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']

/-- Rotation of four sums. -/
theorem sum_rot4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (F : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

/-- Exchange of the outer and inner of four sums. -/
theorem sum_swap14 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (F : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ b, ∑ c, ∑ a, F a b c d := by
  rw [sum_rot4]
  have e : ∀ b, ∑ c, ∑ d, ∑ a, F a b c d = ∑ d, ∑ c, ∑ a, F a b c d := fun b => Finset.sum_comm
  simp only [e]
  rw [Finset.sum_comm]

/-- A map tensored on the right with an identity commutes with a map of the carrier beside it. -/
theorem openWhiskerRight_mul_one_one' (G : Matrix (X × Z) (X × Y) ℂ) (F : Matrix T T' ℂ) :
    openWhiskerRight T G * ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ F)) =
      ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix Z Z ℂ) ⊗ₖ F)) * openWhiskerRight T' G := by
  ext ⟨x, z, t⟩ ⟨x', y, t'⟩
  simp only [openWhiskerRight, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single x' (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single t (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single z (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single t' (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, one_mul, mul_one]
  ring

/-- **A map tensored on the left with an identity, cut beside it**: through passages `cT`, `cT'` of the reference
tied by `E` in both directions, `(T ◁ g) (1 ⊗ E ⊗ 1) = (1 ⊗ E ⊗ 1) (T' ◁ g)`. -/
theorem openWhiskerLeft_compress (E : Matrix T T' ℂ) {cT : Matrix (T × X) (X × T) ℂ} {cT' : Matrix (T' × X) (X × T') ℂ}
    (h1 : cT * ((1 : Matrix X X ℂ) ⊗ₖ E) = (E ⊗ₖ (1 : Matrix X X ℂ)) * cT')
    (h2 : cTᴴ * (E ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ E) * cT'ᴴ) (g : Matrix (X × Z) (X × Y) ℂ) :
    openWhiskerLeft cT g * ((1 : Matrix X X ℂ) ⊗ₖ (E ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((1 : Matrix X X ℂ) ⊗ₖ (E ⊗ₖ (1 : Matrix Z Z ℂ))) * openWhiskerLeft cT' g := by
  ext ⟨r, t', z⟩ ⟨b, t, y⟩
  have e1 : ∀ t₁ s', ∑ h, cT (t₁, s') (b, h) * E h t = ∑ u, E t₁ u * cT' (u, s') (b, t) := by
    intro t₁ s'
    have := congrFun (congrFun h1 (t₁, s')) (b, t)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply] at this
    simpa [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq'] using this
  have e2 : ∀ u s, ∑ h, E t' h * star (cT' (u, s) (r, h)) = ∑ t₁, star (cT (t₁, s) (r, t')) * E t₁ u := by
    intro u s
    have := congrFun (congrFun h2 (r, t')) (u, s)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply] at this
    simpa [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq'] using this.symm
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    openWhiskerLeft_apply]
  have L : (∑ x, ∑ x₁, ∑ x₂, (∑ t₁, ∑ s, ∑ s', star (cT (t₁, s) (r, t')) * g (s, z) (s', x₂) * cT (t₁, s') (x, x₁)) *
      ((if x = b then (1 : ℂ) else 0) * (E x₁ t * if x₂ = y then 1 else 0))) =
      ∑ t₁, ∑ s, ∑ s', star (cT (t₁, s) (r, t')) * g (s, z) (s', y) * ∑ x₁, cT (t₁, s') (b, x₁) * E x₁ t := by
    rw [Finset.sum_eq_single b (fun x _ hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [hx]) (by simp)]
    simp only [one_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Finset.sum_mul]
    rw [sum_rot4]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have R : (∑ x, ∑ x₁, ∑ x₂, (if r = x then (1 : ℂ) else 0) * (E t' x₁ * if z = x₂ then 1 else 0) *
      ∑ t₁, ∑ s, ∑ s', star (cT' (t₁, s) (x, x₁)) * g (s, x₂) (s', y) * cT' (t₁, s') (b, t)) =
      ∑ u, ∑ s, ∑ s', (∑ x₁, E t' x₁ * star (cT' (u, s) (r, x₁))) * g (s, z) (s', y) * cT' (u, s') (b, t) := by
    rw [Finset.sum_eq_single r (fun x _ hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hx]) (by simp)]
    simp only [one_mul, ite_mul, mul_ite, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [Finset.mul_sum]
    rw [sum_rot4]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [L, R]
  simp only [e1, e2, Finset.mul_sum, Finset.sum_mul]
  rw [sum_swap14]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Generic

/-! ### At a component of the fine opening -/

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- The passed carrier of a word of the fine strands. -/
abbrev wP (w : Word Bool) : PassedCarrier c.R c.hV c.hp := wordPassed c.R c.hV c.hp d.strandCarrier c.pass w

/-- The corner passes the tensor carrier of two words. -/
abbrev wPT (u v : Word Bool) := passesCarrier_tensor c.R c.hV c.hp _ _ (FineCut.wP c u).pass (FineCut.wP c v).pass

/-- The host word of the fine strands. -/
abbrev hostW : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass) := ⟨FineCut.hw⟩

/-- The opened slot reader of a fine strand, as a map of words of the strand carriers. -/
abbrev readerW (p : Bool) (a : Fin (d.codeFamily.slotCount c.sort p)) :
    letterObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass) p ⟶
      letterObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass) p :=
  d.readerEnd c.R c.hV c.hp c.pass p a

/-- The opened slot reader of a fine strand, extended from the corner. -/
abbrev readerExt (p : Bool) (a : Fin (d.codeFamily.slotCount c.sort p)) :
    Matrix (Fin c.k × FineProbeLabel S T p) (Fin c.k × FineProbeLabel S T p) ℂ :=
  carrierSlotReader c.R (d.strandCarrier p) (d.strandReader p) a *
    ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ))

/-- The reading of the slot reader of a fine strand, extended from the corner. -/
theorem readerW_mat (p : Bool) (a : Fin (d.codeFamily.slotCount c.sort p)) :
    (cornerExtend c.V (BimCat.mat (openHom (FineCut.readerW c p a))) :
      Matrix (Fin c.k × FineProbeLabel S T p) (Fin c.k × FineProbeLabel S T p) ℂ) = FineCut.readerExt c p a := by
  have h : cornerExtend c.V (BimCat.mat (BalObj.hom (d.readerEnd c.R c.hV c.hp c.pass p a))) =
      carrierSlotReader c.R (d.strandCarrier p) (d.strandReader p) a *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) := by
    unfold FineCodeData.readerEnd readerProj
    exact cornerExtend_mat_compressEnd _
  have e : openHom (FineCut.readerW c p a) = BalObj.hom (FineCut.readerW c p a) := by
    unfold openHom
    change (Iso.refl _).inv ≫ _ ≫ (Iso.refl _).hom = _
    simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp]
    exact Category.comp_id _
  rw [e]
  exact h

/-- The passage of a fine strand through the host word, as a map of words of the strand carriers. -/
abbrev passW (p : Bool) :
    letterObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass) p ⊗ FineCut.hostW c ⟶
      FineCut.hostW c ⊗ letterObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass) p :=
  wordPass ⟨.letter p⟩ (d.fineLetterPass c.R c.hV c.hp c.pass p) FineCut.hw

/-- The native passage of a fine strand through the host. -/
abbrev passMat (p : Bool) : Matrix ((FineProbeLabel S T true × FineProbeLabel S T false) × FineProbeLabel S T p)
    (FineProbeLabel S T p × (FineProbeLabel S T true × FineProbeLabel S T false)) ℂ :=
  PassedCarrier.mat (c.cPass p FineCut.hw)

/-- **The opened slot reader of a fine strand passes the native passage of the strand through the host in the
passing slot**, extended from the corner: the reading of `(Π ▷ C) c = c (C ◁ Π)`. -/
theorem reader_hostFlip (p : Bool) (a : Fin (d.codeFamily.slotCount c.sort p))
    (hF : (FineCut.readerW c p a ▷ FineCut.hostW c) ≫ FineCut.passW c p =
      FineCut.passW c p ≫ (FineCut.hostW c ◁ FineCut.readerW c p a)) :
    ((c.V * c.Vᴴ) ⊗ₖ FineCut.passMat c p) * openWhiskerRight (FineProbeLabel S T true × FineProbeLabel S T false)
        (FineCut.readerExt c p a) =
      openWhiskerLeft (FineCut.hostRef c) (FineCut.readerExt c p a) * ((c.V * c.Vᴴ) ⊗ₖ FineCut.passMat c p) := by
  have hO : openHom (FineCut.readerW c p a ▷ FineCut.hostW c) ≫ openHom (FineCut.passW c p) =
      openHom (FineCut.passW c p) ≫ openHom (FineCut.hostW c ◁ FineCut.readerW c p a) := by
    rw [← openHom_comp, ← openHom_comp, hF]
  have hA : (cornerExtend c.V (BimCat.mat (openHom (FineCut.readerW c p a ▷ FineCut.hostW c))) :
      Matrix (Fin c.k × (FineProbeLabel S T p × (FineProbeLabel S T true × FineProbeLabel S T false)))
        (Fin c.k × (FineProbeLabel S T p × (FineProbeLabel S T true × FineProbeLabel S T false))) ℂ) =
      openWhiskerRight (FineProbeLabel S T true × FineProbeLabel S T false) (FineCut.readerExt c p a) := by
    rw [openHom_whiskerRight, ← readerW_mat c p a]
    exact cornerExtend_conj_whiskerRight (carrierData c.R (FineCut.wP c (.letter p)).car c.hV c.hp (FineCut.wP c (.letter p)).pass)
      (carrierData c.R (FineCut.wP c (.letter p)).car c.hV c.hp (FineCut.wP c (.letter p)).pass)
      (carrierData c.R (FineCut.wP c FineCut.hw).car c.hV c.hp (FineCut.wP c FineCut.hw).pass)
      (d.codeFamily.compPass ((FineCut.wP c (.letter p)).car.tensor (FineCut.wP c FineCut.hw).car) c.sort c.R.ι)
      (CodeFamily.compPass_tensor c.R _ _) (c.R.compPass_mul' _) (FineCut.wPT c (.letter p) FineCut.hw)
      (d.codeFamily.compPass ((FineCut.wP c (.letter p)).car.tensor (FineCut.wP c FineCut.hw).car) c.sort c.R.ι)
      (CodeFamily.compPass_tensor c.R _ _) (c.R.compPass_mul' _) (FineCut.wPT c (.letter p) FineCut.hw)
      (openHom (FineCut.readerW c p a))
  have hB : (cornerExtend c.V (BimCat.mat (openHom (FineCut.hostW c ◁ FineCut.readerW c p a))) :
      Matrix (Fin c.k × ((FineProbeLabel S T true × FineProbeLabel S T false) × FineProbeLabel S T p))
        (Fin c.k × ((FineProbeLabel S T true × FineProbeLabel S T false) × FineProbeLabel S T p)) ℂ) =
      openWhiskerLeft (FineCut.hostRef c) (FineCut.readerExt c p a) := by
    rw [openHom_whiskerLeft, ← readerW_mat c p a]
    exact cornerExtend_conj_whiskerLeft (carrierData c.R (FineCut.wP c FineCut.hw).car c.hV c.hp (FineCut.wP c FineCut.hw).pass)
      (carrierData c.R (FineCut.wP c (.letter p)).car c.hV c.hp (FineCut.wP c (.letter p)).pass)
      (carrierData c.R (FineCut.wP c (.letter p)).car c.hV c.hp (FineCut.wP c (.letter p)).pass)
      (d.codeFamily.compPass ((FineCut.wP c FineCut.hw).car.tensor (FineCut.wP c (.letter p)).car) c.sort c.R.ι)
      (CodeFamily.compPass_tensor c.R _ _) (c.R.compPass_mul' _) (FineCut.wPT c FineCut.hw (.letter p))
      (d.codeFamily.compPass ((FineCut.wP c FineCut.hw).car.tensor (FineCut.wP c (.letter p)).car) c.sort c.R.ι)
      (CodeFamily.compPass_tensor c.R _ _) (c.R.compPass_mul' _) (FineCut.wPT c FineCut.hw (.letter p))
      (openHom (FineCut.readerW c p a))
  have e : openHom (FineCut.passW c p) = (carrierOpening c.R c.hV c.hp).map (c.cPass p FineCut.hw) :=
    openHom_of_opens (c.opens_pass p FineCut.hw)
  rw [e] at hO
  have hC : (cornerExtend c.V (BimCat.mat ((carrierOpening c.R c.hV c.hp).map (c.cPass p FineCut.hw))) :
      Matrix (Fin c.k × ((FineProbeLabel S T true × FineProbeLabel S T false) × FineProbeLabel S T p))
        (Fin c.k × (FineProbeLabel S T p × (FineProbeLabel S T true × FineProbeLabel S T false))) ℂ) =
      (c.V * c.Vᴴ) ⊗ₖ FineCut.passMat c p := by
    rw [mat_carrierOpening_map]
    unfold cornerExtend
    change (c.V ⊗ₖ (1 : Matrix ((FineProbeLabel S T true × FineProbeLabel S T false) × FineProbeLabel S T p)
        ((FineProbeLabel S T true × FineProbeLabel S T false) × FineProbeLabel S T p) ℂ)) *
        ((1 : Matrix (Fin c.r) (Fin c.r) ℂ) ⊗ₖ FineCut.passMat c p) *
        (c.Vᴴ ⊗ₖ (1 : Matrix (FineProbeLabel S T p × (FineProbeLabel S T true × FineProbeLabel S T false))
          (FineProbeLabel S T p × (FineProbeLabel S T true × FineProbeLabel S T false)) ℂ)) = _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have h1 := congrArg (fun f => cornerExtend c.V (BimCat.mat f)) hO
  have m1 := cornerExtend_mul c.R.specialDaggerFrobenius c.hV
    (BimCat.mat ((carrierOpening c.R c.hV c.hp).map (c.cPass p FineCut.hw)))
    (BimCat.mat (openHom (FineCut.readerW c p a ▷ FineCut.hostW c)))
  have m2 := cornerExtend_mul c.R.specialDaggerFrobenius c.hV
    (BimCat.mat (openHom (FineCut.hostW c ◁ FineCut.readerW c p a)))
    (BimCat.mat ((carrierOpening c.R c.hV c.hp).map (c.cPass p FineCut.hw)))
  have hM := m1.symm.trans (h1.trans m2)
  rw [← hA, ← hB, ← hC]
  exact hM

/-- **A strand passing the host, restricted to the centre on the far side, is the strand passing the centre.** -/
theorem passMat_zEmb (p : Bool) : FineCut.passMat c p *
    ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ zEmb c) =
      (zEmb c ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) * (zStrand c p)ᴴ := by
  have hn : FineCut.passMat c p * ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ natZ c) =
      (natZ c ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) * FineCut.passMat c p :=
    congrArg PassedCarrier.mat (cPass_natZ c p)
  have hz : zStrand c p = ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ (zEmb c)ᴴ) *
      (FineCut.passMat c p)ᴴ * (zEmb c ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) := rfl
  rw [hz, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, zEmb_proj c, ← hn,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, zEmb_natZ]

/-- The corner projection of the fine cut, as a left multiplication. -/
theorem corner_eq_leftAction :
    c.V * c.Vᴴ = frobeniusLeftAction (d.codeFamily.compMulOf c.sort c.R.ι) (c.V * c.Vᴴ * c.R.unitCol) :=
  IntertwinesRightProduct.eq_leftAction c.R.specialDaggerFrobenius.leftUnit (Matrix.mul_one _) c.hp

/-- The corner projection of the fine cut is its own right multiplication. -/
theorem corner_frobRight :
    frobRight (d.codeFamily.compMulOf c.sort c.R.ι) (c.V * c.Vᴴ * c.R.unitCol) = c.V * c.Vᴴ := by
  have hcomm : ∀ a, c.V * c.Vᴴ * frobeniusLeftAction (d.codeFamily.compMulOf c.sort c.R.ι) a =
      frobeniusLeftAction (d.codeFamily.compMulOf c.sort c.R.ι) a * (c.V * c.Vᴴ) := fun a =>
    c.hV.central _ (frobeniusLeftAction_intertwines _ _ c.R.specialDaggerFrobenius.assoc)
  exact (eq_frobRight_of_comm c.R.specialDaggerFrobenius _ hcomm).symm

/-- The corner of the fine cut passes the centre. -/
theorem zRef_corner : zRef c * ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (Fin (zDim c)) (Fin (zDim c)) ℂ)) =
    ((1 : Matrix (Fin (zDim c)) (Fin (zDim c)) ℂ) ⊗ₖ (c.V * c.Vᴴ)) * zRef c :=
  ((ReferenceLetter.passesCarrier_iff_natural (zRef_unitary c).1 (zRef_unitary c).2 (corner_frobRight c)).mp (zRef_passes c))

/-- The slot reader of a fine strand commutes with the corner. -/
theorem slotReader_corner (p : Bool) (a : Fin (d.codeFamily.slotCount c.sort p)) :
    carrierSlotReader c.R (d.strandCarrier p) (d.strandReader p) a *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) =
      ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) *
        carrierSlotReader c.R (d.strandCarrier p) (d.strandReader p) a := by
  rw [corner_eq_leftAction c]
  exact actionReader_left_comm c.R.specialDaggerFrobenius _ _
    (frobeniusLeftAction_intertwines _ _ c.R.specialDaggerFrobenius.assoc)

theorem corner_idem : (c.V * c.Vᴴ) * (c.V * c.Vᴴ) = c.V * c.Vᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc c.Vᴴ, c.hV.iso, Matrix.one_mul]

/-- **The opened slot reader of a fine strand flips the passage of the strand through the centre** in the passing
slot, against the passage of the centre through the fine reference. -/
theorem reader_centreFlip (p : Bool) (a : Fin (d.codeFamily.slotCount c.sort p))
    (hF : (FineCut.readerW c p a ▷ FineCut.hostW c) ≫ FineCut.passW c p =
      FineCut.passW c p ≫ (FineCut.hostW c ◁ FineCut.readerW c p a)) :
    ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ zStrand c p) * openWhiskerLeft (zRef c) (FineCut.readerExt c p a) =
      openWhiskerRight (Fin (zDim c)) (FineCut.readerExt c p a) *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ zStrand c p) := by
  have hM := reader_hostFlip c p a hF
  set G := FineCut.readerExt c p a with hG
  set E := zEmb c
  set P := c.V * c.Vᴴ
  set sZ := zStrand c p
  set cP := FineCut.passMat c p
  have hPG : (P ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) * G = G := by
    rw [hG, ← Matrix.mul_assoc, ← slotReader_corner c p a, Matrix.mul_assoc, ← mul_kronecker_mul, corner_idem,
      Matrix.mul_one]
  have hGP : G * (P ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) = G := by
    rw [hG, Matrix.mul_assoc, ← mul_kronecker_mul, corner_idem, Matrix.mul_one]
  -- cut the host to the centre on the passed leg
  have e := congrArg (fun M => M * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ
    ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ E))) hM
  simp only at e
  have hcut : (P ⊗ₖ cP) * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ
      ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ E)) =
      ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ (E ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ))) *
        (P ⊗ₖ sZᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, passMat_zEmb c p]
  rw [Matrix.mul_assoc, openWhiskerRight_mul_one_one', ← Matrix.mul_assoc, hcut, Matrix.mul_assoc,
    Matrix.mul_assoc, hcut, ← Matrix.mul_assoc (openWhiskerLeft (hostRef c) G),
    openWhiskerLeft_compress E (hostRef_zEmb c) (hostRef_adj_zEmb c), Matrix.mul_assoc] at e
  have hEE : ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ (Eᴴ ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ))) *
      ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ (E ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ))) = 1 := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, zEmb_iso c, one_kronecker_one,
      one_kronecker_one]
  have key := congrArg (fun M => ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ
    (Eᴴ ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ))) * M) e
  simp only [← Matrix.mul_assoc, hEE, Matrix.one_mul] at key
  -- key : (P ⊗ sZᴴ) (Θ ▷ Z) = (Z ◁ Θ) (P ⊗ sZᴴ)
  have hR1 : (P ⊗ₖ (1 : Matrix (FineProbeLabel S T p × Fin (zDim c)) (FineProbeLabel S T p × Fin (zDim c)) ℂ)) *
      openWhiskerRight (Fin (zDim c)) G = openWhiskerRight (Fin (zDim c)) G := by
    rw [← openWhiskerRight_kron_one, openWhiskerRight_mul_openWhiskerRight, hPG]
  have hL1 : openWhiskerLeft (zRef c) G *
      (P ⊗ₖ (1 : Matrix (Fin (zDim c) × FineProbeLabel S T p) (Fin (zDim c) × FineProbeLabel S T p) ℂ)) =
      openWhiskerLeft (zRef c) G := by
    rw [← openWhiskerLeft_kron_one (zRef_unitary c).1 (zRef_corner c),
      ← openWhiskerLeft_mul (zRef_unitary c).2, hGP]
  have k2 : ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ sZᴴ) * openWhiskerRight (Fin (zDim c)) G =
      openWhiskerLeft (zRef c) G * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ sZᴴ) := by
    calc ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ sZᴴ) * openWhiskerRight (Fin (zDim c)) G
        = ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ sZᴴ) * ((P ⊗ₖ (1 : Matrix (FineProbeLabel S T p × Fin (zDim c))
            (FineProbeLabel S T p × Fin (zDim c)) ℂ)) * openWhiskerRight (Fin (zDim c)) G) := by rw [hR1]
      _ = (P ⊗ₖ sZᴴ) * openWhiskerRight (Fin (zDim c)) G := by
          rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      _ = openWhiskerLeft (zRef c) G * (P ⊗ₖ sZᴴ) := key
      _ = (openWhiskerLeft (zRef c) G * (P ⊗ₖ (1 : Matrix (Fin (zDim c) × FineProbeLabel S T p)
            (Fin (zDim c) × FineProbeLabel S T p) ℂ))) * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ sZᴴ) := by
          rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [hL1]
  -- key : (1 ⊗ sZᴴ)(Θ ▷ Z) = (Z ◁ Θ)(1 ⊗ sZᴴ)
  have hu : ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ sZ) * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ sZᴴ) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, (zStrand_unitary c p).2, one_kronecker_one]
  have hu' : ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ sZᴴ) * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ sZ) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, (zStrand_unitary c p).1, one_kronecker_one]
  have k3 : openWhiskerLeft (zRef c) G = (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ sZᴴ) *
      openWhiskerRight (Fin (zDim c)) G) * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ sZ) := by
    rw [k2, Matrix.mul_assoc, hu', Matrix.mul_one]
  rw [k3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- **The slot projections of a fine strand pass the host in the passing slot** (the graded monodromy of the fine
cut). -/
theorem reader_passFlip (p : Bool) (a : Fin (d.codeFamily.slotCount c.sort p)) :
    (FineCut.readerW c p a ▷ FineCut.hostW c) ≫ FineCut.passW c p =
      FineCut.passW c p ≫ (FineCut.hostW c ◁ FineCut.readerW c p a) := by
  have hM := d.fineCutCrossings_monodromyGraded c.R c.hV c.hp c.pass c.hk c.full c.vacR c.vacL c.hzR c.hzL c.hmin
  cases p
  · have h := c.crossings.projFlip_host_L hM a
    unfold DetectorPassage.EndoFlip at h
    exact h
  · have h := c.crossings.projFlip_host_R hM a
    unfold DetectorPassage.EndoFlip at h
    exact h

/-- **The extended slot reader of a fine strand is good at the base of the centre tower**: left-linear,
commuting with the right actions of the fine reference through the strand, and flipping the passage of the strand
through the centre. -/
theorem reader_good (p : Bool) (a : Fin (d.codeFamily.slotCount c.sort p)) :
    CentreTowerData.ReaderGood (D := (FineCut.centreWire c).towerData) (a := some p) 0 (FineCut.readerExt c p a) := by
  have cu := (d.codeFamily.compPass_unitary (d.strandCarrier p) c.sort c.R.ι c.R.iso (c.R.comm _)).1
  have cu' := (d.codeFamily.compPass_unitary (d.strandCarrier p) c.sort c.R.ι c.R.iso (c.R.comm _)).2
  have pm := (fineStrandLetter c p).passMul_apply
  have hΘ : LeftLin (d.codeFamily.compMulOf c.sort c.R.ι)
      (carrierSlotReader c.R (d.strandCarrier p) (d.strandReader p) a) := fun b =>
    actionReader_left_comm c.R.specialDaggerFrobenius _ _
      (frobeniusLeftAction_intertwines _ _ c.R.specialDaggerFrobenius.assoc)
  have hP : LeftLin (d.codeFamily.compMulOf c.sort c.R.ι)
      ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) := by
    rw [← cornerExtend_one]
    exact leftLin_cornerExtend c.R.specialDaggerFrobenius c.hV (cornerLeftComm_one _)
  refine ⟨leftLin_mul hP hΘ, ?_, ?_⟩
  · intro b
    have h1 : carrierSlotReader c.R (d.strandCarrier p) (d.strandReader p) a *
        openedRight (d.codeFamily.compMulOf c.sort c.R.ι) c.R.unitCol (d.strandPassages c.R p)
          (frobeniusLeftAction (d.codeFamily.compMulOf c.sort c.R.ι) b) =
        openedRight (d.codeFamily.compMulOf c.sort c.R.ι) c.R.unitCol (d.strandPassages c.R p)
          (frobeniusLeftAction (d.codeFamily.compMulOf c.sort c.R.ι) b) *
          carrierSlotReader c.R (d.strandCarrier p) (d.strandReader p) a := by
      rw [openedRight_eq_rightActM cu cu' pm]
      exact actionReader_right_comm _ _ (openedActionReader_right c.R (d.strandReader p) a) _
    have h2 := openedRight_comm_corner c.R.specialDaggerFrobenius cu cu' pm c.hp
      (frobeniusLeftAction (d.codeFamily.compMulOf c.sort c.R.ι) b)
    change carrierSlotReader c.R (d.strandCarrier p) (d.strandReader p) a *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) *
        openedRight (d.codeFamily.compMulOf c.sort c.R.ι) c.R.unitCol (d.strandPassages c.R p)
          (frobeniusLeftAction (d.codeFamily.compMulOf c.sort c.R.ι) b) =
      openedRight (d.codeFamily.compMulOf c.sort c.R.ι) c.R.unitCol (d.strandPassages c.R p)
          (frobeniusLeftAction (d.codeFamily.compMulOf c.sort c.R.ι) b) *
        (carrierSlotReader c.R (d.strandCarrier p) (d.strandReader p) a *
          ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)))
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  · exact reader_centreFlip c p a (reader_passFlip c p a)

end FineCut

end SymPlGH.Paper.Section15
