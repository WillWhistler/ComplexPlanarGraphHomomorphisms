module

public import SymPlGH.Evaluation.Odd.Record.HullMarginals
public import SymPlGH.Evaluation.Odd.Record.AlgebraicReading
public import SymPlGH.Evaluation.Odd.Record.ComplexEmbeddingAlgebraic
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerChecks
public import SymPlGH.Problem.ConjugateClosedPresentation
public import SymPlGH.Problem.CommonPresentationField
public import SymPlGH.Algebra.RelationLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# One algebraic reading of the whole lifts

See Section 15.

A diagram of the generators of the neutral category is read over any field with a conjugation, once values of the
further generators are given (`Diag.omegaK`); the fibre reading is the complex one (`Diag.omega_eq_omegaK`), a ring map
compatible with the conjugations carries one reading to the other (`Diag.map_omegaK`), and the complex reading is a
polynomial in the entries of the values and their conjugates (`Diag.algPolyMat_omegaK`).

For finitely many families of generators, each with the same relations between the physical states and their fibre
readings at a support and with algebraic Gram values of the fibre readings of the states, one algebraic point keeps all
the Gram values, so all the relations; one number field `L'`, closed under complex conjugation and containing the field
of the datum and the algebraic point, carries the values of the generators, and the reading of the states over `L'`
is defined on all states, sends each physical state diagram to its reading and is injective on the span of the
physical state diagrams (`exists_algebraicReadings`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SiteMatrix WordSiteIdx siteKron siteAdj siteSwap siteMul siteUnit sgn)
open AlgebraicReading
open scoped Matrix

/-! ### Site matrices under a ring map -/

section Map

variable {S : SiteAlphabet} {K K' : Type} [Field K] [Field K'] (j : K →+* K')

/-- A ring map keeps the signs. -/
theorem map_sgn (e : ZMod 2) : j (sgn K e) = sgn K' e := by
  unfold sgn
  split_ifs <;> simp

/-- Ring maps preserve the site product. -/
theorem siteMul_map (t : Fin S.types) : (siteMul (S := S) (𝕜 := K) t).map j = siteMul (S := S) (𝕜 := K') t := by
  ext y x
  simp only [siteMul, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Ring maps preserve the site unit. -/
theorem siteUnit_map (t : Fin S.types) : (siteUnit (S := S) (𝕜 := K) t).map j = siteUnit (S := S) (𝕜 := K') t := by
  ext y x
  simp only [siteUnit, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Ring maps preserve the site swap. -/
theorem siteSwap_map (t t' : Fin S.types) :
    (siteSwap (S := S) (𝕜 := K) t t').map j = siteSwap (S := S) (𝕜 := K') t t' := by
  ext y x
  simp only [siteSwap, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · exact map_sgn j _
  · exact map_zero j

/-- Ring maps commute with site Kronecker products. -/
theorem siteKron_map {X Y X' Y' : List (Fin S.types)} (A : SiteMatrix K S X Y) (B : SiteMatrix K S X' Y') :
    (siteKron A B).map j = siteKron (A.map j) (B.map j) := by
  ext y x
  simp [siteKron, Matrix.kroneckerMap_apply, map_mul]

/-- Ring maps compatible with the conjugations commute with the site adjoint. -/
theorem siteAdj_map {cj : K →+* K} {cj' : K' →+* K'} (hj : ∀ x, j (cj x) = cj' (j x)) {X Y : List (Fin S.types)}
    (A : SiteMatrix K S X Y) : (siteAdj cj A).map j = siteAdj cj' (A.map j) := by
  ext y x
  simp [siteAdj, Matrix.map_apply, Matrix.transpose_apply, hj]

/-- A matrix sent to zero by a ring map of fields is zero. -/
theorem eq_zero_of_map_eq_zero {m n : Type} {A : Matrix m n K} (h : A.map j = 0) : A = 0 := by
  ext y x
  apply j.injective
  have e := congrFun (congrFun h y) x
  simpa using e

end Map

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### The reading over a field -/

section OmegaK

variable {G : W.Gens} {K : Type} [Field K]

/-- **The reading of a diagram over a field** with a conjugation `cj` and values `wv` of the further generators: the
identity, `siteMul`, `siteUnit`, `siteSwap`, the values, products, `siteKron` and `siteAdj cj`. -/
def Diag.omegaK (cj : K →+* K) (wv : ∀ k, SiteMatrix K (pieceSites G.spin G.parity) (G.src k) (G.tgt k)) :
    ∀ {U V : List (Fin G.pieces)}, Diag G U V → SiteMatrix K (pieceSites G.spin G.parity) U V
  | _, _, .id _ => 1
  | _, _, .mul a => siteMul (S := pieceSites G.spin G.parity) a
  | _, _, .unit a => siteUnit (S := pieceSites G.spin G.parity) a
  | _, _, .symm a c => siteSwap (S := pieceSites G.spin G.parity) a c
  | _, _, .gen k => wv k
  | _, _, .comp g f => Diag.omegaK cj wv g * Diag.omegaK cj wv f
  | _, _, .tensor f g => siteKron (Diag.omegaK cj wv f) (Diag.omegaK cj wv g)
  | _, _, .adj f => siteAdj cj (Diag.omegaK cj wv f)

/-- **The fibre reading is the complex reading** with the complex conjugation and the fibre values. -/
theorem Diag.omega_eq_omegaK : ∀ {U V : List (Fin G.pieces)} (d : Diag G U V),
    d.omega = d.omegaK (starRingEnd ℂ) G.wval
  | _, _, .id _ => rfl
  | _, _, .mul _ => rfl
  | _, _, .unit _ => rfl
  | _, _, .symm _ _ => rfl
  | _, _, .gen _ => rfl
  | _, _, .comp g f => by
    show g.omega * f.omega = g.omegaK (starRingEnd ℂ) G.wval * f.omegaK (starRingEnd ℂ) G.wval
    rw [Diag.omega_eq_omegaK g, Diag.omega_eq_omegaK f]
  | _, _, .tensor f g => by
    show siteKron f.omega g.omega = siteKron (f.omegaK (starRingEnd ℂ) G.wval) (g.omegaK (starRingEnd ℂ) G.wval)
    rw [Diag.omega_eq_omegaK f, Diag.omega_eq_omegaK g]
  | _, _, .adj f => by
    show siteAdj (starRingEnd ℂ) f.omega = siteAdj (starRingEnd ℂ) (f.omegaK (starRingEnd ℂ) G.wval)
    rw [Diag.omega_eq_omegaK f]

/-- **A ring map compatible with the conjugations carries the reading** to the reading with the mapped values. -/
theorem Diag.map_omegaK {K' : Type} [Field K'] (j : K →+* K') {cj : K →+* K} {cj' : K' →+* K'}
    (hj : ∀ x, j (cj x) = cj' (j x)) (wv : ∀ k, SiteMatrix K (pieceSites G.spin G.parity) (G.src k) (G.tgt k)) :
    ∀ {U V : List (Fin G.pieces)} (d : Diag G U V),
      (d.omegaK cj wv).map j = d.omegaK cj' (fun k => (wv k).map j)
  | _, _, .id _ => Matrix.map_one _ (map_zero j) (map_one j)
  | _, _, .mul a => siteMul_map (S := pieceSites G.spin G.parity) j a
  | _, _, .unit a => siteUnit_map (S := pieceSites G.spin G.parity) j a
  | _, _, .symm a c => siteSwap_map (S := pieceSites G.spin G.parity) j a c
  | _, _, .gen _ => rfl
  | _, _, .comp g f => by
    show (g.omegaK cj wv * f.omegaK cj wv).map j = g.omegaK cj' (fun k => (wv k).map j) *
      f.omegaK cj' (fun k => (wv k).map j)
    rw [Matrix.map_mul, Diag.map_omegaK j hj wv g, Diag.map_omegaK j hj wv f]
  | _, _, .tensor f g => by
    show (siteKron (f.omegaK cj wv) (g.omegaK cj wv)).map j =
      siteKron (f.omegaK cj' (fun k => (wv k).map j)) (g.omegaK cj' (fun k => (wv k).map j))
    rw [siteKron_map, Diag.map_omegaK j hj wv f, Diag.map_omegaK j hj wv g]
  | _, _, .adj f => by
    show (siteAdj cj (f.omegaK cj wv)).map j = siteAdj cj' (f.omegaK cj' (fun k => (wv k).map j))
    rw [siteAdj_map j hj, Diag.map_omegaK j hj wv f]

/-- **The complex reading of a diagram is a polynomial in the values of the further generators** and their
conjugates, with algebraic coefficients. -/
theorem Diag.algPolyMat_omegaK {σ : Type}
    (gen : (σ → ℂ) → ∀ k, SiteMatrix ℂ (pieceSites G.spin G.parity) (G.src k) (G.tgt k))
    (hgen : ∀ k, AlgPolyMat fun w => gen w k) :
    ∀ {U V : List (Fin G.pieces)} (d : Diag G U V), AlgPolyMat fun w => d.omegaK (starRingEnd ℂ) (gen w)
  | _, _, .id _ => algPolyMat_one
  | _, _, .mul a => algPolyMat_siteMul (S := pieceSites G.spin G.parity) a
  | _, _, .unit a => algPolyMat_siteUnit (S := pieceSites G.spin G.parity) a
  | _, _, .symm a c => algPolyMat_siteSwap (S := pieceSites G.spin G.parity) a c
  | _, _, .gen k => hgen k
  | _, _, .comp g f => (Diag.algPolyMat_omegaK gen hgen g).mul (Diag.algPolyMat_omegaK gen hgen f)
  | _, _, .tensor f g => (Diag.algPolyMat_omegaK gen hgen f).siteKron (Diag.algPolyMat_omegaK gen hgen g)
  | _, _, .adj f => (Diag.algPolyMat_omegaK gen hgen f).siteAdj

/-- The entries of the values of the further generators. -/
abbrev Gens.Entries (G : W.Gens) : Type :=
  Σ k : G.idx, WordSiteIdx (pieceSites G.spin G.parity) (G.tgt k) × WordSiteIdx (pieceSites G.spin G.parity) (G.src k)

/-- The entries of the fibre values of the further generators. -/
def Gens.entries (G : W.Gens) : G.Entries → ℂ := fun i => G.wval i.1 i.2.1 i.2.2

/-- The values of the further generators with given entries. -/
def Gens.ofEntries (G : W.Gens) (w : G.Entries → K) :
    ∀ k, SiteMatrix K (pieceSites G.spin G.parity) (G.src k) (G.tgt k) :=
  fun k => Matrix.of fun y x => w ⟨k, y, x⟩

/-- The generator matrices built from entries are algebraic polynomial matrices. -/
theorem Gens.algPolyMat_ofEntries (G : W.Gens) (k : G.idx) : AlgPolyMat fun w => G.ofEntries w k :=
  fun y x => algPoly_entry (σ := G.Entries) ⟨k, y, x⟩

/-- The generators built from their own entries are the generators. -/
theorem Gens.ofEntries_entries (G : W.Gens) : G.ofEntries G.entries = G.wval := rfl

end OmegaK

/-! ### Bending the inputs to the outputs -/

section Bend

variable {G : W.Gens}

/-- **The cup of a piece**: the unit followed by the adjoint of the product, read as `∑ E_ij ⊗ E_ji`. -/
def Diag.cup (a : Fin G.pieces) : Diag G [] [a, a] := .comp (.adj (.mul a)) (.unit a)

/-- **One input letter bent to the front of the output**: `(1_a ⊗ d) ∘ (cup_a ⊗ 1_U)`. -/
def Diag.bend₁ {a : Fin G.pieces} {U V : List (Fin G.pieces)} (d : Diag G (a :: U) V) : Diag G U (a :: V) :=
  .comp (.tensor (.id [a]) d : Diag G ([a] ++ (a :: U)) ([a] ++ V))
    (.tensor (Diag.cup a) (.id U) : Diag G ([] ++ U) ([a, a] ++ U))

/-- **All the input letters bent to the output**, the first letter last. -/
def Diag.bendAll : ∀ (U V : List (Fin G.pieces)), Diag G U V → Diag G [] (List.reverseAux U V)
  | [], _, d => d
  | a :: U, V, d => Diag.bendAll U (a :: V) (Diag.bend₁ (a := a) d)

variable {K : Type} [Field K]

/-- The reading of the cup of a piece: `E_q ⊗ E_r` has coefficient one exactly when `r` is the transpose of `q`. -/
theorem Diag.cup_omegaK_apply (cj : K →+* K)
    (wv : ∀ k, SiteMatrix K (pieceSites G.spin G.parity) (G.src k) (G.tgt k)) (a : Fin G.pieces)
    (q r : Fin (G.spin a) × Fin (G.spin a)) :
    (Diag.cup a).omegaK cj wv (q, (r, ())) () = if r = (q.2, q.1) then 1 else 0 := by
  simp only [Diag.cup, Diag.omegaK]
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single ((q.1, r.2), ()) (fun y _ hy => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · obtain ⟨⟨y1, y2⟩, ⟨⟩⟩ := y
    simp only [siteAdj, siteMul, siteUnit, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : q.2 = r.1 ∧ y1 = q.1 ∧ y2 = r.2
    · exact absurd (by rw [h.2.1, h.2.2]) hy
    · simp [h]
  · simp only [siteAdj, siteMul, siteUnit, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : r = (q.2, q.1)
    · subst h
      simp
    · rw [ite_eq_right h]
      by_cases h1 : q.2 = r.1
      · have h2 : ¬ q.1 = r.2 := fun h2 => h (Prod.ext h1.symm h2.symm)
        simp [h2]
      · simp [h1]

/-- **The reading of a bent diagram**: the entry at `((p, v), u)` is the entry of the diagram at `(v, (pᵀ, u))`. -/
theorem Diag.bend₁_omegaK_apply (cj : K →+* K)
    (wv : ∀ k, SiteMatrix K (pieceSites G.spin G.parity) (G.src k) (G.tgt k)) {a : Fin G.pieces}
    {U V : List (Fin G.pieces)} (d : Diag G (a :: U) V) (p : Fin (G.spin a) × Fin (G.spin a))
    (v : WordSiteIdx (pieceSites G.spin G.parity) V) (u : WordSiteIdx (pieceSites G.spin G.parity) U) :
    (Diag.bend₁ (a := a) d).omegaK cj wv (p, v) u = d.omegaK cj wv v ((p.2, p.1), u) := by
  simp only [Diag.bend₁, Diag.omegaK]
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single (p, ((p.2, p.1), u)) (fun m _ hm => ?_)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · obtain ⟨q, ⟨r, u'⟩⟩ := m
    change ((1 : SiteMatrix K (pieceSites G.spin G.parity) [a] [a]) (p, ()) (q, ()) *
      d.omegaK cj wv v (r, u')) * ((Diag.cup a).omegaK cj wv (q, (r, ())) () *
        (1 : SiteMatrix K (pieceSites G.spin G.parity) U U) u' u) = 0
    have hc := Diag.cup_omegaK_apply cj wv a q r
    by_cases hq : p = q
    · subst hq
      by_cases hr : r = (p.2, p.1)
      · subst hr
        by_cases hu : u' = u
        · subst hu
          exact absurd rfl hm
        · exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Matrix.one_apply_ne hu))
      · exact mul_eq_zero_of_right _ (mul_eq_zero_of_left (hc.trans (ite_eq_right hr)) _)
    · exact mul_eq_zero_of_left (mul_eq_zero_of_left
        (Matrix.one_apply_ne (fun h : ((p, ()) : WordSiteIdx (pieceSites G.spin G.parity) [a]) = (q, ()) =>
          hq (Prod.mk.inj h).1)) _) _
  · change ((1 : SiteMatrix K (pieceSites G.spin G.parity) [a] [a]) (p, ()) (p, ()) *
      d.omegaK cj wv v ((p.2, p.1), u)) * ((Diag.cup a).omegaK cj wv (p, ((p.2, p.1), ())) () *
        (1 : SiteMatrix K (pieceSites G.spin G.parity) U U) u u) = _
    have hc : (Diag.cup a).omegaK cj wv (p, ((p.2, p.1), ())) () = 1 :=
      (Diag.cup_omegaK_apply cj wv a p (p.2, p.1)).trans (ite_eq_left rfl)
    calc _ = (1 * d.omegaK cj wv v ((p.2, p.1), u)) * (1 * 1) :=
          congrArg₂ (· * ·) (congrArg₂ (· * ·) (Matrix.one_apply_eq _) rfl)
            (congrArg₂ (· * ·) hc (Matrix.one_apply_eq _))
      _ = d.omegaK cj wv v ((p.2, p.1), u) := by ring

/-- The Gram trace of two matrices is the sum of the products of their entries. -/
theorem trace_conjTranspose_mul_eq_sum {m n : Type} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    ((A)ᴴ * B).trace = ∑ yx : m × n, Star.star (A yx.1 yx.2) * B yx.1 yx.2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type' (fun y x => Star.star (A y x) * B y x)).symm

/-- The coordinates of a bent matrix: `((p, v), u) ↦ (v, (pᵀ, u))`. -/
def bendIdxEquiv (a : Fin G.pieces) (U V : List (Fin G.pieces)) :
    WordSiteIdx (pieceSites G.spin G.parity) (a :: V) × WordSiteIdx (pieceSites G.spin G.parity) U ≃
      WordSiteIdx (pieceSites G.spin G.parity) V × WordSiteIdx (pieceSites G.spin G.parity) (a :: U) where
  toFun yu := (yu.1.2, ((yu.1.1.2, yu.1.1.1), yu.2))
  invFun vx := (((vx.2.1.2, vx.2.1.1), vx.1), vx.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Bending a letter keeps the Gram traces** of the fibre readings. -/
theorem Diag.gram_bend₁ {a : Fin G.pieces} {U V : List (Fin G.pieces)} (d d' : Diag G (a :: U) V) :
    (((Diag.bend₁ (a := a) d).omega)ᴴ * (Diag.bend₁ (a := a) d').omega).trace = ((d.omega)ᴴ * d'.omega).trace := by
  rw [trace_conjTranspose_mul_eq_sum, trace_conjTranspose_mul_eq_sum]
  simp only [Diag.omega_eq_omegaK]
  refine Fintype.sum_equiv (bendIdxEquiv a U V) _ _ fun yu => ?_
  obtain ⟨⟨p, v⟩, u⟩ := yu
  rw [Diag.bend₁_omegaK_apply, Diag.bend₁_omegaK_apply]
  rfl

/-- **Bending all the letters keeps the Gram traces** of the fibre readings. -/
theorem Diag.gram_bendAll : ∀ (U V : List (Fin G.pieces)) (d d' : Diag G U V),
    (((Diag.bendAll U V d).omega)ᴴ * (Diag.bendAll U V d').omega).trace = ((d.omega)ᴴ * d'.omega).trace
  | [], _, _, _ => rfl
  | _ :: U, _, d, d' => (Diag.gram_bendAll U _ _ _).trans (Diag.gram_bend₁ d d')

end Bend

/-! ### A number field closed under conjugation -/

open SymPlGH.GHStatement (conjugateClosedExactField conjugateClosedExactFieldConj conjugateClosedExactFieldConj_complex)
open SymPlGH.Statement (conjugateClosedQbarField_mem qbarEmbed_surjective_on_algebraic)
open SymPlGH.Bridge (qbarComplexEmbedding)

variable (L) in
/-- **One number field for the datum and finitely many algebraic numbers** (Section 15): a field with a complex
embedding, closed under complex conjugation, containing the field of the datum and the given algebraic numbers. -/
theorem exists_conjField {σ : Type} [Fintype σ] (w : σ → ℂ) (hw : ∀ i, IsAlgebraic ℚ (w i)) :
    ∃ (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K) (lift : σ → L'.K),
      (∀ c, L'.complexEmbedding (ι c) = L.complexEmbedding c) ∧
      (∀ c, L'.complexEmbedding (conj' c) = starRingEnd ℂ (L'.complexEmbedding c)) ∧
      ∀ i, L'.complexEmbedding (lift i) = w i := by
  classical
  choose qv hqv using fun i => qbarEmbed_surjective_on_algebraic qbarComplexEmbedding (w i) (hw i)
  let cs : Finset Qbar := L.extensionConstants ∪ Finset.univ.image qv
  refine ⟨conjugateClosedExactField cs, (L.intoGenerated cs Finset.subset_union_left).toRingHom,
    conjugateClosedExactFieldConj cs, fun i => ⟨qv i, conjugateClosedQbarField_mem cs (qv i)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))⟩, fun c => rfl,
    fun c => conjugateClosedExactFieldConj_complex cs c, fun i => hqv i⟩

/-! ### One algebraic reading of the diagrams -/

section Transfer

variable {E : Type} [Fintype E] (G : E → W.Gens) [∀ e, Fintype (G e).idx] (z : E → R.Reg → L.K)

/-- The complex reading of a combination of physical maps is the combination of their complex readings. -/
theorem cplx_sum {u v : List (Fin R.letters)} {ι' : Type} (s : Finset ι') (c : ι' → L.K) (f : ι' → R.OMap u v) :
    cplx (∑ i ∈ s, c i • f i) = ∑ i ∈ s, L.complexEmbedding (c i) • cplx (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact SymPlGH.Evaluation.Odd.Record.cplx_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SymPlGH.Evaluation.Odd.Record.cplx_add,
      SymPlGH.Evaluation.Odd.Record.cplx_smul, ih]

/-- **One algebraic reading for finitely many generator families** (Section 15): when every family `G e` has the
same relations between its physical diagrams at the support `z e` and its fibre readings, and the Gram values
`Tr(ω(d)^* ω(d'))` of the fibre readings of its states are algebraic, there are a number field `L'` with complex
embedding `j`, containing the field of the datum (`ι`) and closed under conjugation (`conj'`), values `wv e` of the
further generators over `L'`, and readings `Ω e` of the maps between neutral words, semilinear over `ι`, sending each
physical diagram to its reading over `L'` and injective on the span of the physical diagrams; the values read by `j`
keep every polynomial identity of the fibre values in their entries and conjugates. The Gram values of the maps
between nonempty words are those of their bends to states (`Diag.gram_bendAll`). -/
theorem exists_algebraicReadings (hsame : ∀ e, SameRelations (G := G e) (z e))
    (hgram : ∀ e (V : List (Fin (G e).pieces)) (d d' : Diag (G e) [] V),
      IsAlgebraic ℚ (((d.omega)ᴴ * d'.omega).trace)) :
    ∃ (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
      (wv : ∀ e k, SiteMatrix L'.K (pieceSites (G e).spin (G e).parity) ((G e).src k) ((G e).tgt k))
      (Ω : ∀ e (U V : List (Fin (G e).pieces)), R.OMap (W.wword (U.map (G e).ty)) (W.wword (V.map (G e).ty)) →ₛₗ[ι]
        SiteMatrix L'.K (pieceSites (G e).spin (G e).parity) U V),
      (∀ c, L'.complexEmbedding (ι c) = L.complexEmbedding c) ∧
      (∀ c, L'.complexEmbedding (conj' c) = starRingEnd ℂ (L'.complexEmbedding c)) ∧
      (∀ e U V (d : Diag (G e) U V), Ω e U V (d.phys (z e)) = d.omegaK conj' (wv e)) ∧
      (∀ e U V, ∀ x ∈ genSpan (G e) (z e) U V, Ω e U V x = 0 → x = 0) ∧
      ∀ f : ((Σ e, (G e).Entries) → ℂ) → ℂ, AlgPoly f → f (fun i => (G i.1).entries i.2) = 0 →
        f (fun i => L'.complexEmbedding (wv i.1 i.2.1 i.2.2.1 i.2.2.2)) = 0 := by
  classical
  -- the Gram values of all diagrams are those of their bends, so algebraic
  have hgram' : ∀ e (U V : List (Fin (G e).pieces)) (d d' : Diag (G e) U V),
      IsAlgebraic ℚ (((d.omega)ᴴ * d'.omega).trace) := fun e U V d d' => by
    rw [← Diag.gram_bendAll U V d d']
    exact hgram e _ _ _
  -- the polynomial readings of the diagrams in the entries of all the families
  let gen : ∀ e, ((Σ e, (G e).Entries) → ℂ) →
      ∀ k, SiteMatrix ℂ (pieceSites (G e).spin (G e).parity) ((G e).src k) ((G e).tgt k) :=
    fun e w => (G e).ofEntries fun i => w ⟨e, i⟩
  have hgen : ∀ e k, AlgPolyMat fun w => gen e w k := fun e k y x =>
    algPoly_entry (σ := Σ e, (G e).Entries) ⟨e, k, y, x⟩
  obtain ⟨w, hw, hgw, htr⟩ := exists_algebraic_gram (fun i => (G i.1).entries i.2)
    (T := Σ e, List (Fin (G e).pieces) × List (Fin (G e).pieces))
    (fun t => WordSiteIdx (pieceSites (G t.1).spin (G t.1).parity) t.2.2)
    (fun t => WordSiteIdx (pieceSites (G t.1).spin (G t.1).parity) t.2.1)
    (fun t => Diag (G t.1) t.2.1 t.2.2) (fun t d w => d.omegaK (starRingEnd ℂ) (gen t.1 w))
    (fun t d => Diag.algPolyMat_omegaK (gen t.1) (hgen t.1) d)
    (fun t d d' => ((d.omega)ᴴ * d'.omega).trace) (fun t d d' => hgram' t.1 t.2.1 t.2.2 d d')
    (fun t d d' => by
      show ((d.omegaK (starRingEnd ℂ) (G t.1).wval)ᴴ * d'.omegaK (starRingEnd ℂ) (G t.1).wval).trace = _
      rw [← Diag.omega_eq_omegaK, ← Diag.omega_eq_omegaK])
  -- the field
  obtain ⟨L', ι, conj', lift, hι, hconj, hlift⟩ := exists_conjField L w hw
  let wv : ∀ e k, SiteMatrix L'.K (pieceSites (G e).spin (G e).parity) ((G e).src k) ((G e).tgt k) :=
    fun e => (G e).ofEntries fun i => lift ⟨e, i⟩
  have hmapd : ∀ e U V (d : Diag (G e) U V),
      (d.omegaK conj' (wv e)).map L'.complexEmbedding = d.omegaK (starRingEnd ℂ) (gen e w) := by
    intro e U V d
    rw [Diag.map_omegaK L'.complexEmbedding hconj (wv e) d]
    congr 1
    funext k
    ext y x
    simp only [wv, gen, Gens.ofEntries, Matrix.map_apply, Matrix.of_apply, hlift]
  -- the relations of the diagrams at the algebraic point are those of the fibre readings
  have hrel : ∀ e U V (s : Finset (Diag (G e) U V)) (c : Diag (G e) U V → ℂ),
      ∑ d ∈ s, c d • d.omegaK (starRingEnd ℂ) (gen e w) = 0 ↔ ∑ d ∈ s, c d • d.omega = 0 := fun e U V s c =>
    sum_smul_eq_zero_iff_of_gram s _ _ one_ne_zero (fun d _ d' _ => by rw [hgw ⟨e, U, V⟩ d d', one_mul]) c
  -- the readings over `L'` of a combination of diagrams
  have hcomb : ∀ e U V (s : Finset (Diag (G e) U V)) (c : Diag (G e) U V → L.K),
      (∑ d ∈ s, ι (c d) • d.omegaK conj' (wv e)).map L'.complexEmbedding =
        ∑ d ∈ s, L.complexEmbedding (c d) • d.omegaK (starRingEnd ℂ) (gen e w) := by
    intro e U V s c
    ext y x
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, hι]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hmapd e U V d, Matrix.map_apply]
  -- the reading over `L'`
  have hΩ : ∀ e (U V : List (Fin (G e).pieces)), ∃ Ω : R.OMap (W.wword (U.map (G e).ty))
      (W.wword (V.map (G e).ty)) →ₛₗ[ι] SiteMatrix L'.K (pieceSites (G e).spin (G e).parity) U V,
        ∀ d : Diag (G e) U V, Ω (d.phys (z e)) = d.omegaK conj' (wv e) := by
    intro e U V
    let _ : Module L.K (SiteMatrix L'.K (pieceSites (G e).spin (G e).parity) U V) := Module.compHom _ ι
    obtain ⟨φ, hφ⟩ := SymPlGH.Algebra.exists_linearMap_of_relations (K := L.K)
      (fun d : Diag (G e) U V => d.phys (z e)) (fun d => d.omegaK conj' (wv e)) (fun s c hs => by
        change ∑ d ∈ s, ι (c d) • d.omegaK conj' (wv e) = 0
        apply eq_zero_of_map_eq_zero L'.complexEmbedding
        rw [hcomb]
        refine (hrel e U V s _).2 (((hsame e) U V s _).1 ?_)
        rw [← cplx_sum, hs]
        exact SymPlGH.Evaluation.Odd.Record.cplx_zero)
    exact ⟨{ toFun := φ, map_add' := φ.map_add, map_smul' := φ.map_smul }, hφ⟩
  choose Ω hΩd using hΩ
  refine ⟨L', ι, conj', wv, Ω, hι, hconj, hΩd, fun e U V x hx hx0 => ?_, fun f hf hf0 => ?_⟩
  · -- injectivity on the span of the physical diagrams
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    have hsum : ∑ d ∈ c.support, c d • d.phys (z e) = c.sum fun d a => a • d.phys (z e) := rfl
    rw [← hsum] at hx0 ⊢
    have h1 : ∑ d ∈ c.support, ι (c d) • d.omegaK conj' (wv e) = 0 :=
      (Finset.sum_congr rfl fun d _ => by rw [← hΩd, ← LinearMap.map_smulₛₗ]).trans
        ((map_sum (Ω e U V) (fun d => c d • d.phys (z e)) c.support).symm.trans hx0)
    have h2 := congrArg (Matrix.map · L'.complexEmbedding) h1
    simp only [hcomb, Matrix.map_zero _ (map_zero _)] at h2
    have h3 := ((hsame e) U V c.support _).2 ((hrel e U V c.support _).1 h2)
    rw [← cplx_sum] at h3
    exact cplx_injective (h3.trans SymPlGH.Evaluation.Odd.Record.cplx_zero.symm)
  · -- the polynomial identities
    have hwv : (fun i : Σ e, (G e).Entries => L'.complexEmbedding (wv i.1 i.2.1 i.2.2.1 i.2.2.2)) = w := by
      funext i
      exact hlift i
    rw [hwv]
    exact htr f hf hf0

end Transfer

/-! ### The reading over the new field on the span of the diagrams -/

section Corollaries

variable {L' : ExactFieldPresentation} {ι : L.K →+* L'.K} {conj' : L'.K →+* L'.K}

/-- **The new conjugation extends the conjugation of the datum.** -/
theorem conj'_ι_of (laws' : R.Laws) (hι : ∀ c, L'.complexEmbedding (ι c) = L.complexEmbedding c)
    (hconj : ∀ c, L'.complexEmbedding (conj' c) = starRingEnd ℂ (L'.complexEmbedding c)) (c : L.K) :
    conj' (ι c) = ι (R.conj c) := by
  apply L'.complexEmbedding.injective
  rw [hconj, hι, hι, laws'.conj_embedding]

/-- The site adjoint is additive. -/
theorem siteAdj_add {S : SiteAlphabet} {K : Type} [Field K] (cj : K →+* K) {X Y : List (Fin S.types)}
    (A B : SiteMatrix K S X Y) : siteAdj cj (A + B) = siteAdj cj A + siteAdj cj B := by
  ext y x
  simp [siteAdj]

/-- The site adjoint is semilinear for the conjugation. -/
theorem siteAdj_smul {S : SiteAlphabet} {K : Type} [Field K] (cj : K →+* K) {X Y : List (Fin S.types)} (c : K)
    (A : SiteMatrix K S X Y) : siteAdj cj (c • A) = cj c • siteAdj cj A := by
  ext y x
  simp [siteAdj]

/-- The site Kronecker product with zero on the left is zero. -/
theorem siteKron_zero_left {S : SiteAlphabet} {K : Type} [Field K] {X Y X' Y' : List (Fin S.types)}
    (B : SiteMatrix K S X' Y') : siteKron (0 : SiteMatrix K S X Y) B = 0 := by
  ext y x
  simp [siteKron]

/-- The site Kronecker product with zero on the right is zero. -/
theorem siteKron_zero_right {S : SiteAlphabet} {K : Type} [Field K] {X Y X' Y' : List (Fin S.types)}
    (A : SiteMatrix K S X Y) : siteKron A (0 : SiteMatrix K S X' Y') = 0 := by
  ext y x
  simp [siteKron]

/-- The site Kronecker product is additive on the left. -/
theorem siteKron_add_left {S : SiteAlphabet} {K : Type} [Field K] {X Y X' Y' : List (Fin S.types)}
    (A A' : SiteMatrix K S X Y) (B : SiteMatrix K S X' Y') : siteKron (A + A') B = siteKron A B + siteKron A' B := by
  ext y x
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.add_apply, add_mul]

/-- The site Kronecker product is additive on the right. -/
theorem siteKron_add_right {S : SiteAlphabet} {K : Type} [Field K] {X Y X' Y' : List (Fin S.types)}
    (A : SiteMatrix K S X Y) (B B' : SiteMatrix K S X' Y') : siteKron A (B + B') = siteKron A B + siteKron A B' := by
  ext y x
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.add_apply, mul_add]

/-- The site Kronecker product is linear on the left under scalars. -/
theorem siteKron_smul_left {S : SiteAlphabet} {K : Type} [Field K] {X Y X' Y' : List (Fin S.types)} (c : K)
    (A : SiteMatrix K S X Y) (B : SiteMatrix K S X' Y') : siteKron (c • A) B = c • siteKron A B := by
  ext y x
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- The site Kronecker product is linear on the right under scalars. -/
theorem siteKron_smul_right {S : SiteAlphabet} {K : Type} [Field K] {X Y X' Y' : List (Fin S.types)} (c : K)
    (A : SiteMatrix K S X Y) (B : SiteMatrix K S X' Y') : siteKron A (c • B) = c • siteKron A B := by
  ext y x
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

variable {G : W.Gens} {z : R.Reg → L.K}
  {wv : ∀ k, SiteMatrix L'.K (pieceSites G.spin G.parity) (G.src k) (G.tgt k)}
  (Ω : ∀ U V : List (Fin G.pieces), R.OMap (W.wword (U.map G.ty)) (W.wword (V.map G.ty)) →ₛₗ[ι]
    SiteMatrix L'.K (pieceSites G.spin G.parity) U V)
  (hΩ : ∀ U V (d : Diag G U V), Ω U V (d.phys z) = d.omegaK conj' wv)
include hΩ

/-- **The reading over the new field is multiplicative on the span of the diagrams.** -/
theorem Ω_ocomp {U V X : List (Fin G.pieces)} {g : R.OMap (W.wword (V.map G.ty)) (W.wword (X.map G.ty))}
    {f : R.OMap (W.wword (U.map G.ty)) (W.wword (V.map G.ty))} (hg : g ∈ genSpan G z V X)
    (hf : f ∈ genSpan G z U V) : Ω U X (ocomp laws g f) = Ω V X g * Ω U V f := by
  refine two_span_induction (fun g f => Ω U X (ocomp laws g f) = Ω V X g * Ω U V f) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hg hf
  · intro f
    rw [ocomp_zero_left, map_zero, map_zero, Matrix.zero_mul]
  · intro g
    rw [ocomp_zero_right, map_zero, map_zero, Matrix.mul_zero]
  · intro g g' f h1 h2
    rw [← ocompL_apply, map_add, LinearMap.add_apply, ocompL_apply, ocompL_apply, map_add, h1, h2, map_add,
      Matrix.add_mul]
  · intro g f f' h1 h2
    rw [← ocompL_apply, map_add, ocompL_apply, ocompL_apply, map_add, h1, h2, map_add, Matrix.mul_add]
  · intro c g f h1
    rw [← ocompL_apply, map_smul, LinearMap.smul_apply, ocompL_apply, LinearMap.map_smulₛₗ, h1,
      LinearMap.map_smulₛₗ, Matrix.smul_mul]
  · intro c g f h1
    rw [← ocompL_apply, map_smul, ocompL_apply, LinearMap.map_smulₛₗ, h1, LinearMap.map_smulₛₗ, Matrix.mul_smul]
  · rintro _ ⟨e, rfl⟩ _ ⟨d, rfl⟩
    exact (hΩ U X (Diag.comp e d)).trans (congrArg₂ (· * ·) (hΩ V X e).symm (hΩ U V d).symm)

/-- **The reading over the new field reads tensor products as `siteKron`** on the span of the diagrams. -/
theorem Ω_tensor {U V U' V' : List (Fin G.pieces)} {f : R.OMap (W.wword (U.map G.ty)) (W.wword (V.map G.ty))}
    {g : R.OMap (W.wword (U'.map G.ty)) (W.wword (V'.map G.ty))} (hf : f ∈ genSpan G z U V)
    (hg : g ∈ genSpan G z U' V') :
    Ω (U ++ U') (V ++ V') (ocast R (wword_map_append U U').symm (wword_map_append V V').symm (otensor laws f g)) =
      siteKron (Ω U V f) (Ω U' V' g) := by
  refine two_span_induction (fun f g => Ω (U ++ U') (V ++ V') (ocast R (wword_map_append U U').symm
      (wword_map_append V V').symm (otensor laws f g)) = siteKron (Ω U V f) (Ω U' V' g)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · intro g
    rw [← otensorL_apply, map_zero, LinearMap.zero_apply, ocast_zero, map_zero, map_zero, siteKron_zero_left]
  · intro f
    rw [← otensorL_apply, map_zero, ocast_zero, map_zero, map_zero, siteKron_zero_right]
  · intro f f' g h1 h2
    rw [← otensorL_apply, map_add, LinearMap.add_apply, ocast_add, otensorL_apply, otensorL_apply, map_add, h1, h2,
      map_add, siteKron_add_left]
  · intro f g g' h1 h2
    rw [← otensorL_apply, map_add, ocast_add, otensorL_apply, otensorL_apply, map_add, h1, h2, map_add,
      siteKron_add_right]
  · intro c f g h1
    rw [← otensorL_apply, map_smul, LinearMap.smul_apply, ocast_smul, otensorL_apply, LinearMap.map_smulₛₗ, h1,
      LinearMap.map_smulₛₗ, siteKron_smul_left]
  · intro c f g h1
    rw [← otensorL_apply, map_smul, ocast_smul, otensorL_apply, LinearMap.map_smulₛₗ, h1, LinearMap.map_smulₛₗ,
      siteKron_smul_right]
  · rintro _ ⟨d, rfl⟩ _ ⟨d', rfl⟩
    exact (hΩ _ _ (Diag.tensor d d')).trans (congrArg₂ siteKron (hΩ U V d).symm (hΩ U' V' d').symm)

/-- **The reading over the new field reads adjoints as `siteAdj conj'`** on the span of the diagrams, when the new
conjugation extends the conjugation of the datum. -/
theorem Ω_adj (hcι : ∀ c, conj' (ι c) = ι (R.conj c)) {U V : List (Fin G.pieces)}
    {f : R.OMap (W.wword (U.map G.ty)) (W.wword (V.map G.ty))} (hf : f ∈ genSpan G z U V) :
    Ω V U (oadj laws f) = siteAdj conj' (Ω U V f) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, rfl⟩ := hx
    exact (hΩ V U (Diag.adj d)).trans (congrArg (siteAdj conj') (hΩ U V d).symm)
  | zero =>
    rw [oadj_zero, map_zero, map_zero]
    ext y x
    simp [siteAdj]
  | add x y _ _ h1 h2 => rw [oadj_add, map_add, h1, h2, map_add, siteAdj_add]
  | smul c x _ h1 => rw [oadj_smul, LinearMap.map_smulₛₗ, h1, LinearMap.map_smulₛₗ, siteAdj_smul, hcι]

end Corollaries

/-! ### Operators and the word product over a field -/

section Products

variable {G : W.Gens} {K : Type} [Field K]

end Products

section StateMul

variable {L' : ExactFieldPresentation} {ι : L.K →+* L'.K} {conj' : L'.K →+* L'.K} {G : W.Gens}
  {z : R.Reg → L.K} {wv : ∀ k, SiteMatrix L'.K (pieceSites G.spin G.parity) (G.src k) (G.tgt k)}

variable (Ω : ∀ U V : List (Fin G.pieces), R.OMap (W.wword (U.map G.ty)) (W.wword (V.map G.ty)) →ₛₗ[ι]
    SiteMatrix L'.K (pieceSites G.spin G.parity) U V)
  (hΩ : ∀ U V (d : Diag G U V), Ω U V (d.phys z) = d.omegaK conj' wv)
include hΩ

end StateMul

/-! ### Rank one and evenness at the algebraic point -/

section RankOne

variable {E : Type} {G : E → W.Gens} {L' : ExactFieldPresentation} {conj' : L'.K →+* L'.K}
  {wv : ∀ e k, SiteMatrix L'.K (pieceSites (G e).spin (G e).parity) ((G e).src k) ((G e).tgt k)}

end RankOne

section Even

end Even

/-! ### The hypotheses from a reading at an atom -/

section Producers

variable {G : W.Gens} {e : W.Atom} {ρ : W.AtomReading G.ty G.spin G.parity e}

/-- The diagrams cut by an atom are neutral maps at the atom. -/
theorem neutralAt_phys_gens (hW : W.Laws) (hG : G.Laws) {U V : List (Fin G.pieces)} (d : Diag G U V) :
    W.NeutralAt e (d.phys e.1) :=
  ⟨neutralMap_phys hW hG e.2.1 d, by rw [phys_cut hW hG e.2.1 e.2.2.2.1 e.2.2.1 d, ocut_ocut laws, e.2.2.2.1]⟩

/-- **A reading at an atom that reads the further generators reads every diagram** as its fibre reading
(Section 15). -/
theorem Diag.omega_phys_of_gens (hW : W.Laws) (hG : G.Laws) (hρ : ρ.Laws)
    (hgen : ∀ k, ρ.omega (G.src k) (G.tgt k) (cplx ((Diag.gen (G := G) k).phys e.1)) = G.wval k) :
    ∀ {U V : List (Fin G.pieces)} (d : Diag G U V), ρ.omega U V (cplx (d.phys e.1)) = d.omega
  | _, _, .id U => hρ.omega_id U
  | _, _, .mul a => hρ.omega_mul a
  | _, _, .unit a => hρ.omega_unit a
  | _, _, .symm a c => hρ.omega_cross a c
  | _, _, .gen k => hgen k
  | _, _, .comp g f => by
    simp only [Diag.phys, Diag.omega]
    rw [hρ.omega_comp _ _ (neutralAt_phys_gens hW hG f) (neutralAt_phys_gens hW hG g),
      Diag.omega_phys_of_gens hW hG hρ hgen g, Diag.omega_phys_of_gens hW hG hρ hgen f]
  | _, _, .tensor f g => by
    simp only [Diag.phys, Diag.omega]
    rw [hρ.omega_tensor _ _ (neutralAt_phys_gens hW hG f) (neutralAt_phys_gens hW hG g),
      Diag.omega_phys_of_gens hW hG hρ hgen f, Diag.omega_phys_of_gens hW hG hρ hgen g]
  | _, _, .adj f => by
    simp only [Diag.phys, Diag.omega]
    rw [hρ.omega_adj _ (neutralAt_phys_gens hW hG f), Diag.omega_phys_of_gens hW hG hρ hgen f]

end Producers

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
