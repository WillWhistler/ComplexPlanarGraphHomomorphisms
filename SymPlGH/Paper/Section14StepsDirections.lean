module

public import SymPlGH.Paper.Section14DiscValues
public import SymPlGH.Evaluation.Odd.Record.TypeLift
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeBankLFinite

/-!
# Lemma 14.56: finitely many directions (Section 14.10, Lemma 14.56)

The values of the discs at the stations lie on finitely many lines. The proof of the print takes the composite
`T_Δ^* T_Δ`, the disc joined to its mirror image along the front: one gadget at a boundary that consists of the port
twice, whatever the front and the labels. By finite type its values lie on finitely many lines, and
`𝔓_{Δ,ω}(z) = val_Δ(z, ω)^* val_Δ(z, ω)` is the image of one of them under a linear map that depends on the wires of
the port, the right offset and `ω` only (Theorem 13.30 (a)). An operator of rank one determines the line of its
vector.

Here the value of the disc is the reading of a diagram `D` of a family of tensors that contains the datum's
generators (`RecordDatum.GenFamily.realisedAs_liftUnit`), from the port to the front; the gadget is the diagram
`D` followed by its adjoint, from the port to the port, and its reading is `val_Δ(z)^* val_Δ(z)`.

* `discPs` : the operators `𝔓_{Δ,ω}(z)` of all discs with the port `u`, at all labels, right offsets and stations.
* `portWord`, `gadgetRead`, `discP_eq_gadgetRead` : the word of the port at a right offset, and the linear map
  `N ↦ S^* N S` of the station `S = 1_ω` on the port; `𝔓_{Δ,ω}(z)` is the image of the reading of the gadget.
* `lemma_14_56_ops` : **Lemma 14.56, for the operators**: for a family of finite type that realises the coupons, the
  twisted resolutions and the retypings of the letters, the operators `𝔓_{Δ,ω}(z)` of all discs with one port lie on
  finitely many lines; `lemma_14_56_ops_datum`: the same for the datum's own tensors, of whole finite type.
* `discVecs`, `lemma_14_56` : **Lemma 14.56**: the values of the discs at the stations, as vectors of the
  multiplicity spaces `𝓜` of their ports (the rows `ML.mrow` at fronts of line letters), lie on finitely many lines,
  for ports of bounded length: the operator of rank one `𝔓_{Δ,ω}(z)` on the multiplicities is the reading of the
  doubled gadget, and it determines the line of its vector (`LiftedLetters.exists_probeRowBankL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDirections

open Matrix SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Paper.StepsDiscs
  SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (laws : R.Laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (M : MoritaLines R laws)

/-- **The operators of the discs with the port `u`** at all labels, right offsets and stations. -/
def discPs (u : List (Fin n)) : Set (Matrix (R.Reg × WordIdx T.dim u) (R.Reg × WordIdx T.dim u) ℂ) :=
  {P | ∃ (v : List (Fin n)) (D : Expr S u v) (μ : Expr.Labels R.Perms readers D) (ρ : H) (c : Fin M.blocks),
    P = discP T laws mat A readers hreaders M ρ c D μ}

/-- The typed word `R ⊗ Y_u` of the port `u` at the right offset `ρ`. -/
abbrev portWord (u : List (Fin n)) (ρ : H) : R.TWord :=
  .tensor (.letter none) (listWord (T.word u (leftLift T.σ u ρ)))

/-- **The linear map of the station on the gadget**: a map of the port word read in the coordinates of the port and
compressed by the station, `N ↦ S^* N S` with `S` the right action of `1_ω` read in `ℂ`. -/
def gadgetRead (u : List (Fin n)) (ρ : H) (c : Fin M.blocks) :
    Matrix (R.IX (portWord T u ρ)) (R.IX (portWord T u ρ)) ℂ →ₗ[ℂ]
      Matrix (R.Reg × WordIdx T.dim u) (R.Reg × WordIdx T.dim u) ℂ where
  toFun N := ((portStation T laws M ρ u c).map L.complexEmbedding)ᴴ *
    N.submatrix (T.eF u (leftLift T.σ u ρ)).symm (T.eF u (leftLift T.σ u ρ)).symm *
      (portStation T laws M ρ u c).map L.complexEmbedding
  map_add' N N' := by
    have h : (N + N').submatrix (T.eF u (leftLift T.σ u ρ)).symm (T.eF u (leftLift T.σ u ρ)).symm =
        N.submatrix (T.eF u (leftLift T.σ u ρ)).symm (T.eF u (leftLift T.σ u ρ)).symm +
          N'.submatrix (T.eF u (leftLift T.σ u ρ)).symm (T.eF u (leftLift T.σ u ρ)).symm := rfl
    rw [h, Matrix.mul_add, Matrix.add_mul]
  map_smul' t N := by
    have h : (t • N).submatrix (T.eF u (leftLift T.σ u ρ)).symm (T.eF u (leftLift T.σ u ρ)).symm =
        t • N.submatrix (T.eF u (leftLift T.σ u ρ)).symm (T.eF u (leftLift T.σ u ρ)).symm := rfl
    rw [h, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- **`𝔓_{Δ,ω}(z)` is the station's image of the gadget `T_Δ^* T_Δ`**: if the value of the disc is the reading of a
diagram `D` from the port to the front, then `𝔓_{Δ,ω}(z)` is the image under `gadgetRead` of the reading of `D`
followed by its adjoint, a diagram from the port to the port. -/
theorem discP_eq_gadgetRead {G : R.GenFamily} (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)} (D : Expr S u v)
    (μ : Expr.Labels R.Perms readers D)
    (Dg : Diagram G.Gen (portWord T u ρ) (portWord T v ρ))
    (hDg : G.alphabet.read' Dg = ((discVal T laws mat A readers hreaders ρ D μ).map L.complexEmbedding).submatrix
      (T.eF v (leftLift T.σ v ρ)) (T.eF u (leftLift T.σ u ρ))) :
    discP T laws mat A readers hreaders M ρ c D μ =
      gadgetRead T laws M u ρ c (G.alphabet.read' (Diagram.comp Dg (Diagram.adjoint Dg))) := by
  have hread : G.alphabet.read' (Diagram.comp Dg (Diagram.adjoint Dg)) =
      (G.alphabet.read' Dg)ᴴ * G.alphabet.read' Dg := rfl
  set U := (discVal T laws mat A readers hreaders ρ D μ).map L.complexEmbedding
  set St := (portStation T laws M ρ u c).map L.complexEmbedding
  set eX := T.eF u (leftLift T.σ u ρ)
  set eY := T.eF v (leftLift T.σ v ρ)
  have hgad : gadgetRead T laws M u ρ c (G.alphabet.read' (Diagram.comp Dg (Diagram.adjoint Dg))) =
      Stᴴ * (Uᴴ * U) * St := by
    change Stᴴ * (G.alphabet.read' (Diagram.comp Dg (Diagram.adjoint Dg))).submatrix eX.symm eX.symm * St = _
    rw [hread, hDg, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_submatrix]
    simp only [Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rw [hgad]
  change ((discValAt T laws mat A readers hreaders M ρ c D μ).map L.complexEmbedding)ᴴ *
    (discValAt T laws mat A readers hreaders M ρ c D μ).map L.complexEmbedding = _
  unfold discValAt
  rw [Matrix.map_mul]
  change (U * St)ᴴ * (U * St) = _
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

section Family

variable (G : R.GenFamily) (ι : R.datumFamily.Embeds G)

include ι in
/-- **Every operator `𝔓_{Δ,ω}(z)` with the port `u` is the station's image of the reading of a gadget at the port
word**, when the coupons, the twisted resolutions and the retypings of the letters are diagrams of the family. -/
theorem discPs_subset_gadgets
    (hmat : ∀ ρ k, G.RealisedAs (T.eWord (S.input k) (leftLift T.σ (S.input k) ρ))
      (T.eWord (S.output k) (leftLift T.σ (S.output k) ρ)) (mat k))
    (hPi : ∀ t g, G.RealisedAs (X := .tensor (.letter none) (.letter none))
      (Y := .tensor (.letter none) (.letter none)) ((R.eRef).prodCongr R.eRef) ((R.eRef).prodCongr R.eRef)
      (twistedResolution R A t g))
    (hr : ∀ (a : Fin n) (l l' : H),
      G.RealisedAs (T.eLet l a) (T.eLet l' a) (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K))
    (u : List (Fin n)) :
    discPs T laws mat A readers hreaders M u ⊆
      ⋃ p : H × Fin M.blocks, gadgetRead T laws M u p.1 p.2 ''
        Set.range (G.alphabet.read' : Diagram G.Gen (portWord T u p.1) (portWord T u p.1) → _) := by
  rintro _ ⟨v, D, μ, ρ, c, rfl⟩
  have h : G.RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
      (discVal T laws mat A readers hreaders ρ D μ) :=
    RecordDatum.GenFamily.realisedAs_liftUnit G ι T laws mat hmat (twistedResolution R A) hPi readers
      (T.liftedReader readers hreaders)
      (fun l a i => (T.realisedAs_liftedReader readers hreaders l a i).toFamily ι) hr ρ D μ
  obtain ⟨Dg, -, hDg⟩ := h
  refine Set.mem_iUnion.mpr ⟨(ρ, c), _, ⟨Diagram.comp Dg (Diagram.adjoint Dg), rfl⟩, ?_⟩
  exact (discP_eq_gadgetRead T laws mat A readers hreaders M ρ c D μ Dg hDg).symm

include ι in
/-- **Lemma 14.56 (finitely many directions), for the operators**: when the coupons, the twisted resolutions and the
retypings of the letters are diagrams of a family of finite type (the readings of its diagrams between any two words
lie on finitely many lines), the operators `𝔓_{Δ,ω}(z)` of all discs with one port, at all labels, all right offsets
and all stations, lie on finitely many lines. -/
theorem lemma_14_56_ops [Finite H]
    (hFT : ∀ X Y : R.TWord, (projectiveRay ℂ '' Set.range (G.alphabet.read' : Diagram G.Gen X Y → _)).Finite)
    (hmat : ∀ ρ k, G.RealisedAs (T.eWord (S.input k) (leftLift T.σ (S.input k) ρ))
      (T.eWord (S.output k) (leftLift T.σ (S.output k) ρ)) (mat k))
    (hPi : ∀ t g, G.RealisedAs (X := .tensor (.letter none) (.letter none))
      (Y := .tensor (.letter none) (.letter none)) ((R.eRef).prodCongr R.eRef) ((R.eRef).prodCongr R.eRef)
      (twistedResolution R A t g))
    (hr : ∀ (a : Fin n) (l l' : H),
      G.RealisedAs (T.eLet l a) (T.eLet l' a) (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K))
    (u : List (Fin n)) :
    (projectiveRay ℂ '' discPs T laws mat A readers hreaders M u).Finite := by
  refine Set.Finite.subset ?_ (Set.image_mono (discPs_subset_gadgets T laws mat A readers hreaders M G ι hmat hPi hr u))
  rw [Set.image_iUnion]
  exact Set.finite_iUnion fun p => finite_projectiveRay_image ℂ (gadgetRead T laws M u p.1 p.2) _ (hFT _ _)

end Family

/-- **Lemma 14.56, for the operators, at the datum's own tensors**: when the datum has whole finite type and the
coupons, the twisted resolutions and the retypings of the letters are diagrams of the datum. -/
theorem lemma_14_56_ops_datum [Finite H] (hFT : R.FiniteType)
    (hmat : ∀ ρ k, R.RealisedAs (T.eWord (S.input k) (leftLift T.σ (S.input k) ρ))
      (T.eWord (S.output k) (leftLift T.σ (S.output k) ρ)) (mat k))
    (hPi : ∀ t g, R.RealisedAs (X := .tensor (.letter none) (.letter none))
      (Y := .tensor (.letter none) (.letter none)) ((R.eRef).prodCongr R.eRef) ((R.eRef).prodCongr R.eRef)
      (twistedResolution R A t g))
    (hr : ∀ (a : Fin n) (l l' : H),
      R.RealisedAs (T.eLet l a) (T.eLet l' a) (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K))
    (u : List (Fin n)) :
    (projectiveRay ℂ '' discPs T laws mat A readers hreaders M u).Finite :=
  lemma_14_56_ops T laws mat A readers hreaders M R.datumFamily (GenFamily.Embeds.refl _) (hFT : R.tensorsR.FiniteType R.readingR)
    hmat hPi hr u

/-! ## The values as vectors of the multiplicity spaces -/

section Vectors

variable {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The vectors of the values of the discs at the stations**, for ports of length at most `N`: the value
`val_Δ(z, ω)` in the coordinates of the typed words, read in the multiplicity spaces `𝓜` of its port (`ML.mrow`) at a
front whose selected letters are lines and at the station `c`, for all ports, fronts, discs, labels and right
offsets. -/
def discVecs (N : ℕ) : Set M.PRow :=
  {x | ∃ (ρ : H) (u v : List (Fin n)) (D : Expr S u v) (μ : Expr.Labels R.Perms readers D), u.length ≤ N ∧
    ∃ (sv : SelWord R) (ev : sv.letters = T.word v (leftLift T.σ v ρ)), (∀ y ∈ sv, M.isLine y.1) ∧
      ∃ c : Fin M.blocks, x = ML.mrow ((discVal T laws mat A readers hreaders ρ D μ).submatrix
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v (leftLift T.σ v ρ)))
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u (leftLift T.σ u ρ)))) sv ev c}

/-- **Lemma 14.56 (finitely many directions)**: when the datum has whole finite type and the coupons, the twisted
resolutions and the retypings of the letters are diagrams of the datum, the values `val_Δ(z, ω)` of all discs, at
all labels, all right offsets and all stations, as vectors of the multiplicity spaces `𝓜` of their ports, span
finitely many one-dimensional spaces, for ports of bounded length. -/
theorem lemma_14_56 [Fintype H] {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act) (hFT : R.FiniteType)
    (hmat : ∀ ρ k, R.RealisedAs (T.eWord (S.input k) (leftLift T.σ (S.input k) ρ))
      (T.eWord (S.output k) (leftLift T.σ (S.output k) ρ)) (mat k))
    (hPi : ∀ t g, R.RealisedAs (X := .tensor (.letter none) (.letter none))
      (Y := .tensor (.letter none) (.letter none)) ((R.eRef).prodCongr R.eRef) ((R.eRef).prodCongr R.eRef)
      (twistedResolution R A t g))
    (hr : ∀ (a : Fin n) (l l' : H),
      R.RealisedAs (T.eLet l a) (T.eLet l' a) (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K))
    (N : ℕ) :
    (projectiveRay L.K '' discVecs T laws mat A readers hreaders M ML N).Finite := by
  have hreal : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      R.RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
        (T.unitL laws mat A readers hreaders ρ e ℓ) :=
    fun ρ _ _ e ℓ => T.realisedAs_liftUnit laws mat hmat (twistedResolution R A) hPi readers
      (T.liftedReader readers hreaders) (fun l a i => T.realisedAs_liftedReader readers hreaders l a i) hr ρ e ℓ
  obtain ⟨nb, brep, -, -, -, -, -, hbank⟩ := T.exists_probeRowBankL ML hFT hA hreal N
  refine ((Set.finite_range fun r => projectiveRay L.K (brep r)).insert ⊥).subset ?_
  rintro _ ⟨x, ⟨ρ, u, v, D, μ, hu, sv, ev, hl, c, rfl⟩, rfl⟩
  have h := hbank ρ D μ hu 1 1 sv ev hl c
  rw [mul_one, T.typedVal_one hA] at h
  rcases h with h0 | ⟨a, r, ha, hx⟩
  · exact Or.inl ((projectiveRay_eq_bot_iff L.K _).mpr h0)
  · exact Or.inr ⟨r, ((congrArg (projectiveRay L.K) hx).trans (projectiveRay_smul_nonzero L.K a ha _)).symm⟩

end Vectors

end SymPlGH.Paper.StepsDirections
