module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeBankL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeFull

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bank of the probe rows at the lifts from the full frame

Lemma 14.37 (`x x^*` is the reading of a native test at a bounded boundary, and a rank-one positive operator
determines the line of `x`; for a long output the bank is obtained by facing it against its mirror along one interval,
projecting through the same reader layer. The matching matrix indices of the selected line are
summed, and the resulting native test has bounded free
boundary and thus finitely many rays), Lemma 14.24 (its projection is imposed once at the exterior), Theorem 13.16 and
Lemmas 13.19 and 13.28, read in the labelled frame of Lemmas 13.25 and 14.24.

The probe row of any matrix `V` between two words, at an output selected word `sv` of line letters and an output
column `c` with left block `b'`, is read off its doubled matrix `V^* L Rt (1 ⊗ (S V ⊗ 1))` (`MultLines.doubledM_eq`),
for `S` the readers of `sv`. Let `V` be realised by a rooted diagram of a family of generators containing the datum's
generators (the datum's own, or the datum's and the twists for the twisted resolutions of Lemma 14.24). Then that
doubled matrix is read by the doubled diagram of the family (`RecordDatum.GenFamily.reads_doubledDiagram`): the
disk, the left product and the right action of the datum, the reflected disk. Its compressed reading is the
compression of its full reading at the bounded boundary (`RecordDatum.GenFamily.read_doubledDiagram`). So when the
family's generators are the compressions of the readings of a full alphabet of finite type, the probe rows of the
realised matrices from one input word lie in a finite bank (`MultLines.exists_realisedRowBankIn_of_compression`). The
values at the lifts at the label and the twist `1` are realised matrices when the values at the unit are
(`LiftedLetters.realisedAs_typedVal_oneIn`), so the probe rows at the lifts at bounded input words lie in one finite
bank of probe rows (`LiftedLetters.exists_probeRowBankL_of_familyCompression`; at the datum's own generators,
`LiftedLetters.exists_probeRowBankL_of_compression`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The probe row of a matrix on its line is the coefficient of its image** at the left block `b'` of the column
`c`. -/
theorem mrowAt_on_line {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') (q : M.BasisIdx u)
    (jx : Fin (M.size b')) (kx : Fin (M.size c)) :
    M.prowAt u (ML.mrow V sv ev c) (q, ⟨b', jx⟩, ⟨c, kx⟩) =
      ML.basisCoef ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, jx, kx⟩ (V *ᵥ M.basisVec hsize q) := by
  unfold MoritaLines.prowAt
  rw [ML.mrow_mk]
  simp only [↓reduceIte]
  rw [dite_eq_left hb]
  rfl

/-- **The probe row of a matrix vanishes off its line**: off the left block `b'` and the column `c`. -/
theorem mrowAt_off_line {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') (q : M.BasisIdx u)
    (o o' : M.UnitIdx) (hn : ¬ (o.1 = b' ∧ o'.1 = c)) : M.prowAt u (ML.mrow V sv ev c) (q, o, o') = 0 := by
  obtain ⟨b₀, j₀⟩ := o
  obtain ⟨c₀, k₀⟩ := o'
  unfold MoritaLines.prowAt
  rw [ML.mrow_mk]
  by_cases hc : c₀ = c
  · subst hc
    have hb₀ : ¬ M.leftOf sv c₀ = some b₀ := fun e' => hn ⟨(Option.some.inj (hb.symm.trans e')).symm, rfl⟩
    simp [hb₀]
  · simp [hc]

/-- **The doubled probe row of a matrix at two indices of the line is the fixed linear reading of its doubled
matrix**, divided by the conjugate norm of the line. -/
theorem doubledM_core {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b')
    (p p' : M.BasisIdx u) (j j' : Fin (M.size b')) (k k' : Fin (M.size c)) :
    L.complexEmbedding (M.prowAt u (ML.mrow V sv ev c) (p, ⟨b', j⟩, ⟨c, k⟩) *
        R.conj (M.prowAt u (ML.mrow V sv ev c) (p', ⟨b', j'⟩, ⟨c, k'⟩))) =
      (L.complexEmbedding (R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb))))⁻¹ *
        RecordDatum.pairRead (fun z => L.complexEmbedding (M.basisVec hsize p' z))
          (fun t => L.complexEmbedding (R.tripleVec (M.unit b' j' j) (M.basisVec hsize p) (M.unit c k k') t))
          ((R.doubledMat laws v sv V).map L.complexEmbedding) := by
  rw [← R.complexEmbedding_inner laws, ML.doubled_read sv ev hv c b' hb V p p' j j' k k',
    ML.mrowAt_on_line V sv ev c b' hb p j k, ML.mrowAt_on_line V sv ev c b' hb p' j' k']
  have hn : L.complexEmbedding (R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb))) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr (ML.norm_ne sv b' c (M.lineIdx sv b' c hb)))
  rw [map_mul (L.complexEmbedding) _ (R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb)))]
  field_simp

/-- **The doubled probe row of a matrix is the masked fixed linear reading of its doubled matrix** at every pair of
indices (Lemma 14.37). -/
theorem doubledM_eq {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b')
    (i j : M.BasisIdx u × M.UnitIdx × M.UnitIdx) :
    L.complexEmbedding (M.prowAt u (ML.mrow V sv ev c) i * R.conj (M.prowAt u (ML.mrow V sv ev c) j)) =
      (L.complexEmbedding (R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb))))⁻¹ *
        doubledReadC M hsize b' c (i, j) ((R.doubledMat laws v sv V).map L.complexEmbedding) := by
  obtain ⟨p, ⟨bo, jo⟩, ⟨cq, kq⟩⟩ := i
  obtain ⟨p', ⟨bo', jo'⟩, ⟨cq', kq'⟩⟩ := j
  unfold doubledReadC
  simp only
  by_cases hi : bo = b' ∧ cq = c
  · by_cases hj : bo' = b' ∧ cq' = c
    · obtain ⟨hb₁, hc₁⟩ := hi
      obtain ⟨hb₂, hc₂⟩ := hj
      have e₁ : b' = bo := hb₁.symm
      have e₂ : c = cq := hc₁.symm
      have e₃ : b' = bo' := hb₂.symm
      have e₄ : c = cq' := hc₂.symm
      subst e₁ e₂ e₃ e₄
      rw [dite_eq_left (⟨rfl, rfl⟩ : b' = b' ∧ c = c), dite_eq_left (⟨rfl, rfl⟩ : b' = b' ∧ c = c)]
      exact ML.doubledM_core V sv ev hv c b' hb p p' jo jo' kq kq'
    · rw [ML.mrowAt_off_line V sv ev c b' hb p' ⟨bo', jo'⟩ ⟨cq', kq'⟩ hj, map_zero, mul_zero, map_zero,
        dite_eq_left hi, dite_eq_right hj, LinearMap.zero_apply, mul_zero]
  · rw [ML.mrowAt_off_line V sv ev c b' hb p ⟨bo, jo⟩ ⟨cq, kq⟩ hi, zero_mul, map_zero, dite_eq_right hi,
      LinearMap.zero_apply, mul_zero]
end MultLines

/-! ## The doubled diagram in a family of generators -/

namespace RecordDatum.GenFamily

variable (G : R.GenFamily)

/-- **A diagram of a family reads a matrix over the record field** at identifications of the coordinates of its two
words. -/
def ReadsAs {X Y : R.TWord} {α β : Type} (D : Diagram G.Gen X Y) (eX : R.IX X ≃ α) (eY : R.IX Y ≃ β)
    (M : Matrix β α L.K) : Prop :=
  G.alphabet.read' D = (M.map L.complexEmbedding).submatrix eY eX

variable {G}

/-- Readings of diagrams compose: if `D` reads as `A` and `E` as `B`, then `D ≫ E` reads as `B A`. -/
theorem ReadsAs.comp {α β γ : Type} [Fintype β] {X Y Z : R.TWord} {D : Diagram G.Gen X Y}
    {E : Diagram G.Gen Y Z} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {eZ : R.IX Z ≃ γ} {M : Matrix β α L.K}
    {N : Matrix γ β L.K} (hD : G.ReadsAs D eX eY M) (hE : G.ReadsAs E eY eZ N) :
    G.ReadsAs (.comp D E) eX eZ (N * M) := by
  unfold ReadsAs at *
  change G.alphabet.read' E * G.alphabet.read' D = _
  rw [hD, hE]
  show ((N.map L.complexEmbedding).submatrix eZ eY * (M.map L.complexEmbedding).submatrix eY eX :
    Matrix (R.IX Z) (R.IX X) ℂ) = _
  rw [submatrix_mul_equiv, ← Matrix.map_mul]

/-- Readings of diagrams are compatible with tensor products. -/
theorem ReadsAs.tensor {α β γ δ : Type} {X Y Z W : R.TWord} {D : Diagram G.Gen X Y}
    {E : Diagram G.Gen Z W} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {eZ : R.IX Z ≃ γ} {eW : R.IX W ≃ δ}
    {M : Matrix β α L.K} {N : Matrix δ γ L.K} (hD : G.ReadsAs D eX eY M) (hE : G.ReadsAs E eZ eW N) :
    G.ReadsAs (.tensor D E) (eX.prodCongr eZ) (eY.prodCongr eW) (M ⊗ₖ N) := by
  unfold ReadsAs at *
  change G.alphabet.read' D ⊗ₖ G.alphabet.read' E = _
  rw [hD, hE]
  show ((M.map L.complexEmbedding).submatrix eY eX ⊗ₖ (N.map L.complexEmbedding).submatrix eW eZ :
    Matrix (R.IX Y × R.IX W) (R.IX X × R.IX Z) ℂ) = _
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.map_apply, Equiv.prodCongr_apply,
    Prod.map_apply, map_mul]

/-- The adjoint of a diagram reads as the adjoint matrix. -/
theorem ReadsAs.adjoint (laws : R.Laws) {α β : Type} {X Y : R.TWord} {D : Diagram G.Gen X Y}
    {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K} (hD : G.ReadsAs D eX eY M) :
    G.ReadsAs (.adjoint D) eY eX (R.adj M) := by
  unfold ReadsAs at *
  change (G.alphabet.read' D)ᴴ = _
  rw [hD]
  show (((M.map L.complexEmbedding).submatrix eY eX)ᴴ : Matrix (R.IX X) (R.IX Y) ℂ) = _
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.map_apply, RecordDatum.adj,
    Matrix.transpose_apply, laws.conj_embedding, starRingEnd_apply]

variable (G) in
/-- The identity diagram reads as the identity matrix. -/
theorem ReadsAs.id {α : Type} [DecidableEq α] (X : R.TWord) (eX : R.IX X ≃ α) :
    G.ReadsAs (.id X) eX eX (1 : Matrix α α L.K) := by
  unfold ReadsAs
  show (1 : Matrix (R.IX X) (R.IX X) ℂ) = _
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.submatrix_one_equiv]

/-- A diagram of the datum read in a family containing its generators reads the same matrix. -/
theorem ReadsAs.of_datum (ι : R.datumFamily.Embeds G) {α β : Type} {X Y : R.TWord} {D : Diagram R.alph.Gen X Y}
    {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K} (hD : R.ReadsAs D eX eY M) :
    G.ReadsAs (mapDiagram R ι.map D) eX eY M := by
  unfold ReadsAs
  rw [read'_mapDiagram ι D]
  exact hD

/-- **The full reading of a diagram of the datum read in a family** is its full reading at the full readings of the
images of its generators. -/
theorem fullRead'_mapDiagram (ι : R.datumFamily.Embeds G) {df : Option (Fin R.letters) → ℕ}
    (readf : ∀ {X Y : R.TWord}, G.Gen X Y → Word.Mat df X Y) : ∀ {X Y : R.TWord} (D : Diagram R.alph.Gen X Y),
      (readAlphabet G.Gen df readf).read' (mapDiagram R ι.map D) =
        (readAlphabet R.alph.Gen df (fun g => readf (ι.map g))).read' D
  | _, _, .gen _ => rfl
  | _, _, .id _ => rfl
  | _, _, .assoc _ _ _ => rfl
  | _, _, .unitL _ => rfl
  | _, _, .unitR _ => rfl
  | _, _, .comp D E => by
      change (readAlphabet G.Gen df readf).read' (mapDiagram R ι.map E) *
          (readAlphabet G.Gen df readf).read' (mapDiagram R ι.map D) =
        (readAlphabet R.alph.Gen df (fun g => readf (ι.map g))).read' E *
          (readAlphabet R.alph.Gen df (fun g => readf (ι.map g))).read' D
      rw [fullRead'_mapDiagram ι readf D, fullRead'_mapDiagram ι readf E]
  | _, _, .tensor D E => by
      change (readAlphabet G.Gen df readf).read' (mapDiagram R ι.map D) ⊗ₖ
          (readAlphabet G.Gen df readf).read' (mapDiagram R ι.map E) =
        (readAlphabet R.alph.Gen df (fun g => readf (ι.map g))).read' D ⊗ₖ
          (readAlphabet R.alph.Gen df (fun g => readf (ι.map g))).read' E
      rw [fullRead'_mapDiagram ι readf D, fullRead'_mapDiagram ι readf E]
  | _, _, .adjoint D => by
      change ((readAlphabet G.Gen df readf).read' (mapDiagram R ι.map D))ᴴ =
        ((readAlphabet R.alph.Gen df (fun g => readf (ι.map g))).read' D)ᴴ
      rw [fullRead'_mapDiagram ι readf D]

variable (G) in
/-- **The doubled test of a probe row as one diagram of a family** (Lemma 14.37, the finiteness
paragraph of Lemma 14.37): the disk with its readers `DSY` on the middle input, the left product and
the right action along the long word
`v` (diagrams of the datum, read by `rt`) with the two outer references, then the reflected disk `DY`. -/
def doubledDiagram (ι : R.datumFamily.Embeds G) {u v : List (Fin R.letters)}
    (DY DSY : Diagram G.Gen (.tensor (.letter none) (listWord u)) (.tensor (.letter none) (listWord v)))
    (rt : Diagram R.alph.Gen (.tensor (.tensor (.letter none) (listWord v)) (.letter none))
      (.tensor (.letter none) (listWord v))) :
    Diagram G.Gen (.tensor (.letter none) (.tensor (.tensor (.letter none) (listWord u)) (.letter none)))
      (.tensor (.letter none) (listWord u)) :=
  .comp (.comp (.tensor (.id (.letter none)) (.tensor DSY (.id (.letter none))))
    (mapDiagram R ι.map (R.lrDiag v rt))) (.adjoint DY)

/-- **The doubled diagram of a family reads the doubled matrix** `Y^* L Rt (1 ⊗ (S Y ⊗ 1))`. -/
theorem reads_doubledDiagram (ι : R.datumFamily.Embeds G) (laws : R.Laws) {u v : List (Fin R.letters)}
    {DY DSY : Diagram G.Gen (.tensor (.letter none) (listWord u)) (.tensor (.letter none) (listWord v))}
    {rt : Diagram R.alph.Gen (.tensor (.tensor (.letter none) (listWord v)) (.letter none))
      (.tensor (.letter none) (listWord v))}
    {Y SY : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hDY : G.ReadsAs DY (R.eF u) (R.eF v) Y) (hDSY : G.ReadsAs DSY (R.eF u) (R.eF v) SY)
    (hrt : R.ReadsAs rt ((R.eF v).prodCongr R.eRef) (R.eF v) (R.rtMat laws v)) :
    G.ReadsAs (G.doubledDiagram ι DY DSY rt) (R.eRef.prodCongr ((R.eF u).prodCongr R.eRef)) (R.eF u)
      (R.adj Y * (R.lrMat laws v * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (SY ⊗ₖ (1 : Matrix R.Reg R.Reg L.K))))) :=
  (((ReadsAs.id G _ R.eRef).tensor (hDSY.tensor (ReadsAs.id G _ R.eRef))).comp
    (ReadsAs.of_datum ι (R.reads_lrDiag laws v hrt))).comp (ReadsAs.adjoint laws hDY)

variable {df : Option (Fin R.letters) → ℕ} {κl : ∀ a, Matrix (Fin (df a)) (Fin (R.tensorsR.dim a)) ℂ}

/-- **The compressed reading of the doubled diagram of a family is the compression of its full reading** (Lemma 14.24:
the regular projection imposed once at the exterior; Lemma 17.24): the disk and its readers are rooted, and the regular
cut at the long word between the left product and the reflected disk is absorbed by the left product
(`RecordDatum.full_lrDiag_absorb`). -/
theorem read_doubledDiagram (ι : R.datumFamily.Embeds G) (iso : ∀ a, (κl a)ᴴ * κl a = 1)
    (letters : ∀ a : Fin R.letters, κl (some a) * (κl (some a))ᴴ = 1)
    (readf : ∀ {X Y : R.TWord}, G.Gen X Y → Word.Mat df X Y)
    (gen : ∀ {X Y : R.TWord} (g : G.Gen X Y),
      G.read g = (wordCompression R.tensorsR.dim df κl Y)ᴴ * readf g * wordCompression R.tensorsR.dim df κl X)
    (rooted : ∀ {X Y : R.TWord} (g : G.Gen X Y),
      projW R.tensorsR.dim df κl Y * readf g * projW R.tensorsR.dim df κl X = projW R.tensorsR.dim df κl Y * readf g)
    (twoSided : ∀ {X Y : R.TWord} (g : G.Gen X Y), G.two g →
      projW R.tensorsR.dim df κl Y * readf g = readf g * projW R.tensorsR.dim df κl X)
    (mulAbsorb : projW R.tensorsR.dim df κl (.letter none) * readf (ι.map (DatumTensors.Gen.mul (T := R.tensorsR))) =
      readf (ι.map (DatumTensors.Gen.mul (T := R.tensorsR))) * (projW R.tensorsR.dim df κl (.letter none) ⊗ₖ
        (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ)))
    {u v : List (Fin R.letters)}
    (DY DSY : Diagram G.Gen (.tensor (.letter none) (listWord u)) (.tensor (.letter none) (listWord v)))
    (rt : Diagram R.alph.Gen (.tensor (.tensor (.letter none) (listWord v)) (.letter none))
      (.tensor (.letter none) (listWord v)))
    (hDY : DY.Rooted G.two) (hDSY : DSY.Rooted G.two) (hrt : rt.Rooted R.twoGen) :
    G.alphabet.read' (G.doubledDiagram ι DY DSY rt) =
      (wordCompression R.tensorsR.dim df κl (.tensor (.letter none) (listWord u)))ᴴ *
        (readAlphabet G.Gen df readf).read' (G.doubledDiagram ι DY DSY rt) *
        wordCompression R.tensorsR.dim df κl
          (.tensor (.letter none) (.tensor (.tensor (.letter none) (listWord u)) (.letter none))) := by
  have cd := compress_diagram (dc := R.tensorsR.dim) iso (fun g => G.read g) readf (fun g => G.two g) gen
    rooted twoSided
  have hRt : (Diagram.comp (.tensor (.id (.letter none)) (.tensor DSY (.id (.letter none))))
      (mapDiagram R ι.map (R.lrDiag v rt))).Rooted G.two :=
    .comp (.tensor (.two (.id _)) (.tensor hDSY (.two (.id _)))) (rooted_mapDiagram ι (R.rooted_lrDiag v hrt))
  have eY := (cd.2 DY hDY).1
  have eR := (cd.2 _ hRt).1
  have hab := R.full_lrDiag_absorb letters (fun g => readf (ι.map g)) mulAbsorb v rt
  rw [← fullRead'_mapDiagram ι readf] at hab
  have hPw := R.projW_mul_wordCompression iso (.letter none)
  show ((readAlphabet G.Gen R.tensorsR.dim (fun g => G.read g)).read' DY)ᴴ *
      (readAlphabet G.Gen R.tensorsR.dim (fun g => G.read g)).read'
        (Diagram.comp (.tensor (.id (.letter none)) (.tensor DSY (.id (.letter none))))
          (mapDiagram R ι.map (R.lrDiag v rt))) =
    (wordCompression R.tensorsR.dim df κl (.tensor (.letter none) (listWord u)))ᴴ *
      (((readAlphabet G.Gen df readf).read' DY)ᴴ *
        ((readAlphabet G.Gen df readf).read' (mapDiagram R ι.map (R.lrDiag v rt)) *
        ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ
          ((readAlphabet G.Gen df readf).read' DSY ⊗ₖ
            (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ))))) *
      (wordCompression R.tensorsR.dim df κl (.letter none) ⊗ₖ
        (wordCompression R.tensorsR.dim df κl (.tensor (.letter none) (listWord u)) ⊗ₖ
          wordCompression R.tensorsR.dim df κl (.letter none)))
  rw [eY, eR]
  set F := readAlphabet G.Gen df readf
  set wref := wordCompression R.tensorsR.dim df κl (.letter none)
  set wu := wordCompression R.tensorsR.dim df κl (.tensor (.letter none) (listWord u))
  set wv := wordCompression R.tensorsR.dim df κl (.tensor (.letter none) (listWord v))
  set FLR := F.read' (mapDiagram R ι.map (R.lrDiag v rt))
  set FSY := F.read' DSY
  set FY := F.read' DY
  set Pref := projW R.tensorsR.dim df κl (.letter none)
  have hL : ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ
      (FSY ⊗ₖ (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ))) *
      (wref ⊗ₖ (wu ⊗ₖ wref)) = wref ⊗ₖ ((FSY * wu) ⊗ₖ wref) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hR : (Pref ⊗ₖ (1 : Matrix (Word.Index df (.tensor (.tensor (.letter none) (listWord v)) (.letter none)))
      (Word.Index df (.tensor (.tensor (.letter none) (listWord v)) (.letter none))) ℂ)) *
      (wref ⊗ₖ ((FSY * wu) ⊗ₖ wref)) = wref ⊗ₖ ((FSY * wu) ⊗ₖ wref) := by
    rw [← Matrix.mul_kronecker_mul, hPw, Matrix.one_mul]
  have key : projW R.tensorsR.dim df κl (.tensor (.letter none) (listWord v)) *
      (FLR * ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ
        (FSY ⊗ₖ (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ)))) *
      (wref ⊗ₖ (wu ⊗ₖ wref)) =
      FLR * ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ
        (FSY ⊗ₖ (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ))) *
      (wref ⊗ₖ (wu ⊗ₖ wref)) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hL, ← hR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hab]
    simp only [Matrix.mul_assoc, hR]
  calc (wvᴴ * FY * wu)ᴴ * (wvᴴ * (FLR * ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ
        (FSY ⊗ₖ (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ)))) *
        (wref ⊗ₖ (wu ⊗ₖ wref)))
      = wuᴴ * FYᴴ * (projW R.tensorsR.dim df κl (.tensor (.letter none) (listWord v)) *
        (FLR * ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ
          (FSY ⊗ₖ (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ)))) *
        (wref ⊗ₖ (wu ⊗ₖ wref))) := by
        rw [projW]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rfl
    _ = _ := by
        rw [key]
        simp only [Matrix.mul_assoc]

end RecordDatum.GenFamily

/-! ## The bank of the probe rows of realised matrices -/

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The probe rows of the matrices realised in a family** from the input word `u`: at the matrices from `u` realised
by rooted diagrams of the family, the output selected words of line letters and the output columns, read at `u`. -/
def realisedRowsIn (G : R.GenFamily) (u : List (Fin R.letters)) : Set (M.BasisIdx u × M.UnitIdx × M.UnitIdx → L.K) :=
  {x | ∃ (v : List (Fin R.letters)) (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (sv : SelWord R) (ev : sv.letters = v), G.RealisedAs (R.eF u) (R.eF v) V ∧ (∀ s ∈ sv, M.isLine s.1) ∧
      ∃ c : Fin M.blocks, x = M.prowAt u (ML.mrow V sv ev c)}

/-- **The probe rows of the matrices realised in a family from one input word lie in a finite bank, from a full
alphabet of finite type** (Lemma 14.37, the finiteness paragraph of Theorem 13.16 and
Lemmas 13.19, 13.28, 14.24 and 14.37): when the family contains the datum's generators and its
generators are the compressions of the readings of a
full alphabet of finite type, by isometries `κ` unitary at the physical letters, every full generator rooted, the
two-sided ones two-sided, and the full product absorbing the regular projection on its left factor.
Every doubled probe row is, up to the conjugate
norm of its line, a fixed linear reading (one for each pair of blocks) of the full reading of a diagram between the two
words `R ⊗ ((R ⊗ Y_u) ⊗ R)` and `R ⊗ Y_u`, and doubled rows on finitely many rays give a bank of the rows. -/
theorem exists_realisedRowBankIn_of_compression (G : R.GenFamily) (ι : R.datumFamily.Embeds G)
    (df : Option (Fin R.letters) → ℕ)
    (κl : ∀ a, Matrix (Fin (df a)) (Fin (R.tensorsR.dim a)) ℂ) (iso : ∀ a, (κl a)ᴴ * κl a = 1)
    (letters : ∀ a : Fin R.letters, κl (some a) * (κl (some a))ᴴ = 1)
    (readf : ∀ {X Y : R.TWord}, G.Gen X Y → Word.Mat df X Y)
    (hFT : ∀ X Y : R.TWord, (projectiveRay ℂ '' Set.range
      ((readAlphabet G.Gen df readf).read' : Diagram G.Gen X Y → _)).Finite)
    (gen : ∀ {X Y : R.TWord} (g : G.Gen X Y),
      G.read g = (wordCompression R.tensorsR.dim df κl Y)ᴴ * readf g * wordCompression R.tensorsR.dim df κl X)
    (rooted : ∀ {X Y : R.TWord} (g : G.Gen X Y),
      projW R.tensorsR.dim df κl Y * readf g * projW R.tensorsR.dim df κl X = projW R.tensorsR.dim df κl Y * readf g)
    (twoSided : ∀ {X Y : R.TWord} (g : G.Gen X Y), G.two g →
      projW R.tensorsR.dim df κl Y * readf g = readf g * projW R.tensorsR.dim df κl X)
    (mulAbsorb : projW R.tensorsR.dim df κl (.letter none) * readf (ι.map (DatumTensors.Gen.mul (T := R.tensorsR))) =
      readf (ι.map (DatumTensors.Gen.mul (T := R.tensorsR))) * (projW R.tensorsR.dim df κl (.letter none) ⊗ₖ
        (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ)))
    (u : List (Fin R.letters)) :
    ∃ (nb : ℕ) (rep : Fin nb → M.BasisIdx u × M.UnitIdx × M.UnitIdx → L.K), (∀ r, rep r ≠ 0) ∧
      ∀ x ∈ ML.realisedRowsIn G u, InRowBank rep x := by
  classical
  let dec := Fintype.equivFin (Fin M.blocks × Fin M.blocks)
  let Lin : Fin (Fintype.card (Fin M.blocks × Fin M.blocks)) →
      Word.Mat df (.tensor (.letter none) (.tensor (.tensor (.letter none) (listWord u)) (.letter none)))
        (.tensor (.letter none) (listWord u)) →ₗ[ℂ]
        ((M.BasisIdx u × M.UnitIdx × M.UnitIdx) × (M.BasisIdx u × M.UnitIdx × M.UnitIdx) → ℂ) := fun m =>
    LinearMap.pi (fun ij => doubledReadC M hsize (dec.symm m).1 (dec.symm m).2 ij) ∘ₗ
      R.doubledCompress df κl u
  let Dbl : Set ((M.BasisIdx u × M.UnitIdx × M.UnitIdx) × (M.BasisIdx u × M.UnitIdx × M.UnitIdx) → L.K) :=
    {y | ∃ x ∈ ML.realisedRowsIn G u, x ≠ 0 ∧ y = fun ij => x ij.1 * R.conj (x ij.2)}
  have real : ∀ y ∈ Dbl, ∃ (m : Fin (Fintype.card (Fin M.blocks × Fin M.blocks)))
      (D : Diagram (readAlphabet G.Gen df readf).Gen
        (.tensor (.letter none) (.tensor (.tensor (.letter none) (listWord u)) (.letter none)))
        (.tensor (.letter none) (listWord u))) (s : ℂ),
      (fun ij => L.complexEmbedding (y ij)) = s • Lin m ((readAlphabet G.Gen df readf).read' D) := by
    rintro y ⟨x, ⟨v, V, sv, ev, hV, hl, c, rfl⟩, hx, rfl⟩
    cases hb : M.leftOf sv c with
    | none =>
      exfalso
      apply hx
      funext ⟨p, o, q⟩
      unfold MoritaLines.prowAt
      rw [ML.mrow_mk]
      by_cases hq : q.1 = c
      · simp [hq, hb]
      · simp [hq]
    | some b' =>
      subst ev
      have hS := (RecordDatum.realisedAs_selProj laws sv).toFamily ι
      rw [RecordDatum.selProj_eq_selAt] at hS
      have hSYr := hV.comp hS
      obtain ⟨DY, hDY, rY⟩ := hV
      obtain ⟨DSY, hDSY, rSY⟩ := hSYr
      obtain ⟨rt, hrt, rrt⟩ := RecordDatum.realisedAs_rtMat laws sv.letters
      have hG := RecordDatum.GenFamily.reads_doubledDiagram ι laws rY rSY rrt
      have hC := RecordDatum.GenFamily.read_doubledDiagram ι iso letters readf gen rooted twoSided mulAbsorb DY DSY
        rt hDY hDSY hrt
      unfold RecordDatum.GenFamily.ReadsAs at hG
      rw [hG] at hC
      refine ⟨dec (b', c), G.doubledDiagram ι DY DSY rt,
        (L.complexEmbedding (R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb))))⁻¹, ?_⟩
      funext ij
      have hGm : R.doubledCompress df κl u ((readAlphabet G.Gen df readf).read' (G.doubledDiagram ι DY DSY rt)) =
          (R.doubledMat laws sv.letters sv V).map L.complexEmbedding := by
        ext a b
        have := congrFun (congrFun hC ((R.eF u).symm a)) ((R.eRef.prodCongr ((R.eF u).prodCongr R.eRef)).symm b)
        simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
        exact this.symm
      simp only [Pi.smul_apply, smul_eq_mul, Lin, LinearMap.comp_apply, LinearMap.pi_apply, dec,
        Equiv.symm_apply_apply, hGm]
      exact ML.doubledM_eq V sv rfl hl c b' hb ij.1 ij.2
  obtain ⟨n, rep, -, hbank⟩ := exists_bank_of_alphabetRows (readAlphabet G.Gen df readf) hFT Dbl
    (fun _ => _) (fun _ => _) Lin real
  refine SymPlGH.Record.Direct.exists_bank_of_doubledRays R.conj (ML.realisedRowsIn G u) (Set.range rep)
    ((Set.finite_range rep).image _) id ?_
  intro x hxS hx
  rcases hbank _ ⟨x, hxS, hx, rfl⟩ with h0 | ⟨s, r, -, hsr⟩
  · exfalso
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h1 := congrFun h0 (i, i)
    simp only [Pi.zero_apply, mul_eq_zero, map_eq_zero_iff _ (RingHom.injective R.conj), or_self] at h1
    exact hi h1
  · exact ⟨rep r, ⟨r, rfl⟩, s, fun p q => congrFun hsr (p, q)⟩

end MultLines

/-! ## The probe rows at the lifts -/

namespace LiftedLetters

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b}
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

variable (ML : MultLines M hsize)

/-- **The probe rows at the lifts at the label and the twist `1` are probe rows of matrices realised in a family**
when the values at the unit are realised there in the coordinates of the untyped words at their lifts. -/
theorem probeRowsAtL_subset_realisedRowsIn (G : R.GenFamily) (hA : TwistLaws R A act)
    (hreal : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      G.RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
        (T.unitL laws mat A readers hreaders ρ e ℓ))
    (U : List (Fin R.letters)) : T.probeRowsAtL mat A readers hreaders ML U ⊆ ML.realisedRowsIn G U := by
  rintro x ⟨ρ, u, v, e, ℓ, hU, sv, ev, hv, c, rfl⟩
  subst hU
  exact ⟨_, _, sv, ev, T.realisedAs_typedVal_oneIn G hA ρ e ℓ (hreal ρ e ℓ), hv, c, rfl⟩

/-- **The probe rows at the lifts at bounded input words lie in one finite bank of probe rows, from a full alphabet of
finite type of a family** (Theorem 13.16 and Lemmas 13.19, 13.25, 13.28, 14.24 and 14.37): when
the family contains the datum's generators, its generators are the compressions of the readings of a full alphabet of
finite type, by isometries unitary at the physical letters, every full generator rooted, the two-sided ones two-sided
and the full product absorbing the regular projection on its left factor, and the values at the unit are realised in
the family in the coordinates of the untyped words at their lifts (the family of the datum's generators and the twists
at twisted resolutions). -/
theorem exists_probeRowBankL_of_familyCompression [Fintype H] (G : R.GenFamily) (ι : R.datumFamily.Embeds G)
    (df : Option (Fin R.letters) → ℕ)
    (κl : ∀ a, Matrix (Fin (df a)) (Fin (R.tensorsR.dim a)) ℂ) (iso : ∀ a, (κl a)ᴴ * κl a = 1)
    (letters : ∀ a : Fin R.letters, κl (some a) * (κl (some a))ᴴ = 1)
    (readf : ∀ {X Y : R.TWord}, G.Gen X Y → Word.Mat df X Y)
    (hFT : ∀ X Y : R.TWord, (projectiveRay ℂ '' Set.range
      ((readAlphabet G.Gen df readf).read' : Diagram G.Gen X Y → _)).Finite)
    (gen : ∀ {X Y : R.TWord} (g : G.Gen X Y),
      G.read g = (wordCompression R.tensorsR.dim df κl Y)ᴴ * readf g * wordCompression R.tensorsR.dim df κl X)
    (rooted : ∀ {X Y : R.TWord} (g : G.Gen X Y),
      projW R.tensorsR.dim df κl Y * readf g * projW R.tensorsR.dim df κl X = projW R.tensorsR.dim df κl Y * readf g)
    (twoSided : ∀ {X Y : R.TWord} (g : G.Gen X Y), G.two g →
      projW R.tensorsR.dim df κl Y * readf g = readf g * projW R.tensorsR.dim df κl X)
    (mulAbsorb : projW R.tensorsR.dim df κl (.letter none) * readf (ι.map (DatumTensors.Gen.mul (T := R.tensorsR))) =
      readf (ι.map (DatumTensors.Gen.mul (T := R.tensorsR))) * (projW R.tensorsR.dim df κl (.letter none) ⊗ₖ
        (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ)))
    (hA : TwistLaws R A act)
    (hreal : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      G.RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
        (T.unitL laws mat A readers hreaders ρ e ℓ))
    (N : ℕ) : T.ProbeRowBankL mat A readers hreaders ML N :=
  T.exists_probeRowBankL_of_atBanks ML hA (fun U => by
    obtain ⟨nb, rep, hne, h⟩ := ML.exists_realisedRowBankIn_of_compression G ι df κl iso letters readf hFT gen rooted
      twoSided mulAbsorb U
    exact ⟨nb, rep, hne, fun x hx => h x (T.probeRowsAtL_subset_realisedRowsIn ML G hA hreal U hx)⟩) N

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
