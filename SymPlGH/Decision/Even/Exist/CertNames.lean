module

public import SymPlGH.Decision.Even.Exist.CertFamily

/-!
# The names of an even certificate: Schur's lemma

See Lemmas 14.20 and 43.2. The names of a certificate are remainders whose objects are ranges of
minimal native projections of
their host words, pairwise inequivalent and inequivalent to the unit (`RemData.Names`). A native map between two
names is a scalar multiple of the identity when the names agree and zero otherwise, also when one of them is the
unit name `H₀` (`RemData.obj_hom_ne`, `RemData.obj_hom_self`, `RemData.unit_hom_obj`); read in the native class of the
certificate this is the Schur law of the word tests (`RemData.schur`), and native maps from the unit to a name
vanish (`RemData.unitName`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Even.Cert
open scoped Matrix Kronecker BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C}

/-- The comparison of the unit object with the object of the empty word. -/
def flatUnitMat (E : EvenTableLetters D DL DR C) :
    Matrix (OldTable.flatObj E []).X (unitObj D.residuePalette).X ℂ := Matrix.of fun _ _ => 1

/-- `(OldTable.flatObj E []).X` has at most one element. -/
instance subsingleton_flatObj_nil : Subsingleton (OldTable.flatObj E []).X := inferInstanceAs (Subsingleton Unit)

/-- The flat unit matrix is an isometry. -/
theorem flatUnitMat_iso :
    ((flatUnitMat E)ᴴ * flatUnitMat E : Matrix (unitObj D.residuePalette).X (unitObj D.residuePalette).X ℂ) = 1 := by
  refine Matrix.ext fun a b => ?_
  obtain rfl : a = () := Subsingleton.elim a ()
  obtain rfl : b = () := Subsingleton.elim b ()
  simp [flatUnitMat, Matrix.mul_apply]
  rfl

/-- The flat unit matrix is a coisometry. -/
theorem flatUnitMat_coiso :
    (flatUnitMat E * (flatUnitMat E)ᴴ : Matrix (OldTable.flatObj E []).X (OldTable.flatObj E []).X ℂ) = 1 := by
  refine Matrix.ext fun a b => ?_
  obtain rfl : a = b := Subsingleton.elim a b
  simp [flatUnitMat, Matrix.mul_apply]

/-- **The identity of the empty word is a minimal native projection.** -/
theorem isMinimal_one_empty : (OldTable.flatObj E []).IsMinimal 1 := by
  have a₀ : (OldTable.flatObj E []).X := ()
  have : Nonempty (OldTable.flatObj E []).X := ⟨a₀⟩
  refine ⟨⟨one_mem _, Matrix.one_mul 1, conjTranspose_one⟩, one_ne_zero, fun x _ => ⟨x a₀ a₀, ?_⟩⟩
  rw [Matrix.one_mul, Matrix.mul_one]
  refine Matrix.ext fun a b => ?_
  obtain rfl : a = a₀ := Subsingleton.elim _ _
  obtain rfl : b = a := Subsingleton.elim _ _
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

namespace RemData

variable (Q : RemData E)

/-- The inclusion of a remainder on the coordinates of the object of its host word. -/
def inclO (r : ℕ) : Matrix (OldTable.flatObj E (Q.host r)).X (Fin (Q.sz r)) ℂ := Q.incl r

/-- The range projection of a remainder in the object of its host word. -/
def rproj (r : ℕ) : Matrix (OldTable.flatObj E (Q.host r)).X (OldTable.flatObj E (Q.host r)).X ℂ :=
  Q.inclO r * (Q.inclO r)ᴴ

/-- The inclusion of the `r`-th object is an isometry. -/
theorem inclO_iso (r : ℕ) : ((Q.inclO r)ᴴ * Q.inclO r : Matrix (Fin (Q.sz r)) (Fin (Q.sz r)) ℂ) = 1 := Q.iso r

/-- The inclusion of the `r`-th object lies among the maps into its host. -/
theorem inclO_mem (r : ℕ) : Q.inclO r ∈ (Q.obj r).Hom (OldTable.flatObj E (Q.host r)) :=
  ofRange_incl_mem (Y := OldTable.flatObj E (Q.host r)) (ι := Q.inclO r) (iso := Q.iso r) (proj := Q.proj r)

/-- The projection of the `r`-th object fixes its inclusion. -/
theorem rproj_inclO (r : ℕ) : Q.rproj r * Q.inclO r = Q.inclO r := by
  rw [rproj, Matrix.mul_assoc, Q.inclO_iso, Matrix.mul_one]

/-- The adjoint inclusion of a name is fixed by the range projection on the right. -/
theorem inclO_adj_rproj (r : ℕ) : (Q.inclO r)ᴴ * Q.rproj r = (Q.inclO r)ᴴ := by
  rw [rproj, ← Matrix.mul_assoc, Q.inclO_iso, Matrix.one_mul]

/-- **The names among the remainders** (Theorem 42.2): the remainders `r < nN` are ranges of minimal native
projections of their host words, pairwise inequivalent and inequivalent to the unit. -/
structure Names (nN : ℕ) : Prop where
  minimal : ∀ r < nN, (OldTable.flatObj E (Q.host r)).IsMinimal (Q.rproj r)
  distinct : ∀ r < nN, ∀ r' < nN, Equivalent (OldTable.flatObj E (Q.host r)) (OldTable.flatObj E (Q.host r'))
    (Q.rproj r) (Q.rproj r') → r = r'
  notUnit : ∀ r < nN, ¬ Equivalent (OldTable.flatObj E []) (OldTable.flatObj E (Q.host r)) 1 (Q.rproj r)

/-- The native maps between two remainders are the native maps of their host words between the ranges. -/
theorem mem_obj_hom_iff {r r' : ℕ} {f : Matrix (Fin (Q.sz r')) (Fin (Q.sz r)) ℂ} :
    f ∈ (Q.obj r).Hom (Q.obj r') ↔
      Q.inclO r' * f * (Q.inclO r)ᴴ ∈ (OldTable.flatObj E (Q.host r)).Hom (OldTable.flatObj E (Q.host r')) := by
  have h1 := mem_ofRange_hom_iff (Y := OldTable.flatObj E (Q.host r)) (ι := Q.inclO r) (iso := Q.iso r)
    (proj := Q.proj r) (T := Q.obj r') (f := f)
  have h2 := mem_hom_ofRange_iff (Y := OldTable.flatObj E (Q.host r')) (ι := Q.inclO r') (iso := Q.iso r')
    (proj := Q.proj r') (T := OldTable.flatObj E (Q.host r)) (f := f * (Q.inclO r)ᴴ)
  rw [Matrix.mul_assoc]
  exact h1.trans h2

/-- A map between names is recovered from its conjugate by the inclusions. -/
theorem eq_of_conj {r r' : ℕ} (f : Matrix (Fin (Q.sz r')) (Fin (Q.sz r)) ℂ) :
    f = (Q.inclO r')ᴴ * (Q.inclO r' * f * (Q.inclO r)ᴴ) * Q.inclO r := by
  simp only [← Matrix.mul_assoc, Q.inclO_iso, Matrix.one_mul]
  rw [Matrix.mul_assoc, Q.inclO_iso, Matrix.mul_one]

/-- The conjugate of a map between names by the inclusions is fixed by the range projections. -/
theorem rproj_conj {r r' : ℕ} (f : Matrix (Fin (Q.sz r')) (Fin (Q.sz r)) ℂ) :
    Q.rproj r' * (Q.inclO r' * f * (Q.inclO r)ᴴ) * Q.rproj r = Q.inclO r' * f * (Q.inclO r)ᴴ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Q.rproj_inclO, Matrix.mul_assoc, Q.inclO_adj_rproj]

/-- **Native maps between different names vanish** (Lemma 14.20). -/
theorem obj_hom_ne (Mi : MirrorData D.residuePalette) {nN : ℕ} (hN : Q.Names nN) {r r' : ℕ} (hr : r < nN)
    (hr' : r' < nN) (hne : r ≠ r') {f : Matrix (Fin (Q.sz r')) (Fin (Q.sz r)) ℂ}
    (hf : f ∈ (Q.obj r).Hom (Q.obj r')) : f = 0 := by
  have hG := (Q.mem_obj_hom_iff).1 hf
  have h0 := compression_eq_zero Mi (hN.minimal r hr) (hN.minimal r' hr')
    (fun h => hne (hN.distinct r hr r' hr' h)) hG
  rw [Q.rproj_conj] at h0
  rw [Q.eq_of_conj f, h0, Matrix.mul_zero, Matrix.zero_mul]

/-- **Native endomorphisms of a name are scalars** (Lemma 14.20). -/
theorem obj_hom_self {nN : ℕ} (hN : Q.Names nN) {r : ℕ} (hr : r < nN)
    {f : Matrix (Fin (Q.sz r)) (Fin (Q.sz r)) ℂ} (hf : f ∈ (Q.obj r).Hom (Q.obj r)) : ∃ c : ℂ, f = c • 1 := by
  have hG := (Q.mem_obj_hom_iff).1 hf
  obtain ⟨c, hc⟩ := (hN.minimal r hr).corner _ hG
  refine ⟨c, ?_⟩
  rw [Q.rproj_conj] at hc
  rw [Q.eq_of_conj f, hc, Matrix.mul_smul, Matrix.smul_mul, Q.inclO_adj_rproj, Q.inclO_iso]

/-- **Native maps from the unit to a name vanish** (Lemma 14.20, the unit is the name `H₀`). -/
theorem unit_hom_obj (Mi : MirrorData D.residuePalette) {nN : ℕ} (hN : Q.Names nN) {r : ℕ} (hr : r < nN)
    {f : Matrix (Fin (Q.sz r)) (unitObj D.residuePalette).X ℂ} (hf : f ∈ (unitObj D.residuePalette).Hom (Q.obj r)) :
    f = 0 := by
  have h1 : Q.inclO r * f ∈ (unitObj D.residuePalette).Hom (OldTable.flatObj E (Q.host r)) :=
    (mem_hom_ofRange_iff (Y := OldTable.flatObj E (Q.host r)) (ι := Q.inclO r) (iso := Q.iso r)
      (proj := Q.proj r) (T := unitObj D.residuePalette) (f := f)).1 hf
  have hG : Q.inclO r * f * (flatUnitMat E)ᴴ ∈ (OldTable.flatObj E []).Hom (OldTable.flatObj E (Q.host r)) :=
    comp_mem (adjoint_mem Mi (flatUnit_mem E)) h1
  have h0 := compression_eq_zero Mi isMinimal_one_empty (hN.minimal r hr) (hN.notUnit r hr) hG
  rw [Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Q.rproj_inclO] at h0
  have e : f = (Q.inclO r)ᴴ * (Q.inclO r * f * (flatUnitMat E)ᴴ) * flatUnitMat E := by
    simp only [← Matrix.mul_assoc, Q.inclO_iso, Matrix.one_mul]
    rw [Matrix.mul_assoc, flatUnitMat_iso, Matrix.mul_one]
  rw [e, h0, Matrix.mul_zero, Matrix.zero_mul]

/-- Native maps from a name to the unit vanish. -/
theorem obj_hom_unit (Mi : MirrorData D.residuePalette) {nN : ℕ} (hN : Q.Names nN) {r : ℕ} (hr : r < nN)
    {f : Matrix (unitObj D.residuePalette).X (Fin (Q.sz r)) ℂ} (hf : f ∈ (Q.obj r).Hom (unitObj D.residuePalette)) :
    f = 0 := by
  have h := Q.unit_hom_obj Mi hN hr (f := fᴴ) (adjoint_mem Mi hf)
  calc f = (fᴴ)ᴴ := (conjTranspose_conjTranspose f).symm
    _ = 0 := by rw [h, conjTranspose_zero]

/-! ### Schur's lemma in the native class -/

variable (K : KindObjs D.residuePalette)

/-- The map of a one-letter word without its unit. -/
def deunit {Y Z : NativeObject D.residuePalette}
    (g : Matrix (Z.tensor (unitObj D.residuePalette)).X (Y.tensor (unitObj D.residuePalette)).X ℂ) :
    Matrix Z.X Y.X ℂ :=
  (runit Z)ᴴ * g * runit Y

/-- Removing a unit factor keeps a map among the mirror maps. -/
theorem deunit_mem (Mi : MirrorData D.residuePalette) {Y Z : NativeObject D.residuePalette}
    {g : Matrix (Z.tensor (unitObj D.residuePalette)).X (Y.tensor (unitObj D.residuePalette)).X ℂ}
    (hg : g ∈ (Y.tensor (unitObj D.residuePalette)).Hom (Z.tensor (unitObj D.residuePalette))) :
    deunit g ∈ Y.Hom Z :=
  comp_mem (runit_mem Y) (comp_mem hg (adjoint_mem Mi (runit_mem Z)))

/-- Every map into a tensor with the unit is the right unitor applied to its deunited form. -/
theorem eq_reunit {Y Z : NativeObject D.residuePalette}
    (g : Matrix (Z.tensor (unitObj D.residuePalette)).X (Y.tensor (unitObj D.residuePalette)).X ℂ) :
    g = runit Z * deunit g * (runit Y)ᴴ := by
  unfold deunit
  calc g = (runit Z * (runit Z)ᴴ) * g * (runit Y * (runit Y)ᴴ) := by
        rw [runit_coiso, runit_coiso, Matrix.one_mul, Matrix.mul_one]
    _ = runit Z * ((runit Z)ᴴ * g * runit Y) * (runit Y)ᴴ := by simp only [Matrix.mul_assoc]

/-- The size of a one-letter list is the size of the letter. -/
theorem eszL_single (ℓ : ELtr) : eszL (Q.family K).sz [ℓ] = (Q.family K).sz ℓ := by
  simp [eszL]

/-- **Schur's lemma at the names** (Lemma 14.20): a member of the native class of the certificate between two names is
a scalar multiple of the identity if the names agree and zero otherwise. -/
theorem schur (Mi : MirrorData D.residuePalette) {nN : ℕ} (hN : Q.Names nN) {k k' : ℕ} (hk : k ≤ nN)
    (hk' : k' ≤ nN) {G : FM} (hG : G ∈ ((Q.family K).nc Mi).N [.rem k] [.rem k']) :
    ∃ c : ℂ, G = if k = k' then c • fid ((Q.family K).sz (.rem k)) else 0 := by
  obtain ⟨g, hg, rfl⟩ := hG
  have hd := deunit_mem Mi hg
  by_cases h : k = k'
  · subst h
    have hsc : ∃ c : ℂ, deunit g = c • 1 := by
      rcases k with _ | r
      · have hs : Subsingleton ((Q.family K).obj (ELtr.rem 0)).X := inferInstanceAs (Subsingleton Unit)
        have a₀ : ((Q.family K).obj (ELtr.rem 0)).X := ()
        refine ⟨deunit g a₀ a₀, Matrix.ext fun a b => ?_⟩
        obtain rfl : a = a₀ := Subsingleton.elim _ _
        obtain rfl : b = a := Subsingleton.elim _ _
        rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      · exact Q.obj_hom_self hN (by omega) hd
    obtain ⟨c, hc⟩ := hsc
    have hg1 : g = c • 1 := by
      rw [eq_reunit g, hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, runit_coiso]
    refine ⟨c, ?_⟩
    rw [ite_eq_left rfl, hg1, LinearMap.map_smul]
    change c • (Q.family K).flat _ _ 1 = _
    rw [(Q.family K).flat_one, Q.eszL_single K]
  · have h0 : deunit g = 0 := by
      rcases k with _ | r <;> rcases k' with _ | r'
      · exact absurd rfl h
      · exact Q.unit_hom_obj Mi hN (by omega) hd
      · exact Q.obj_hom_unit Mi hN (by omega) hd
      · exact Q.obj_hom_ne Mi hN (by omega) (by omega) (fun e => h (by rw [e])) hd
    refine ⟨0, ?_⟩
    rw [ite_eq_right h, eq_reunit g, h0, Matrix.mul_zero, Matrix.zero_mul, LinearMap.map_zero]

/-- **Native maps from the unit to a name vanish in the native class** (Lemma 14.20). -/
theorem unitName (Mi : MirrorData D.residuePalette) {nN : ℕ} (hN : Q.Names nN) {i : ℕ} (hi : i ≤ nN)
    (hi0 : i ≠ 0) {G : FM} (hG : G ∈ ((Q.family K).nc Mi).N [.rem 0] [.rem i]) : G = 0 := by
  obtain ⟨c, hc⟩ := Q.schur K Mi hN (Nat.zero_le nN) hi hG
  rw [hc, ite_eq_right (fun h => hi0 h.symm)]

end RemData

end SymPlGH.Decision.Even.Exist
