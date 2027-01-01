module

public import SymPlGH.Evaluation.Odd.Record.DatumReading
public import SymPlGH.Evaluation.Odd.Record.Consistency
public import SymPlGH.Evaluation.Odd.Record.NodeFactor
public import SymPlGH.Evaluation.Odd.Record.BendingDatumMatrices
public import SymPlGH.Evaluation.Odd.Record.SelectedNodes
public import SymPlGH.Decision.Spaces.DiagramCompression

/-!
# Typed diagrams of the datum's tensors realising matrices

Theorem 15.22 (the collection of the datum's tensors, closed under composition,
tensor product and adjoints) and Section 14 and Lemmas 14.35 and 14.37. A matrix over the record field between two
coordinate types is *realised* at two words of the typed alphabet of the datum, with identifications of their
coordinates, when its complex image is the reading of a rooted typed diagram (`RecordDatum.RealisedAs`): adjoints are
taken only of two-sided diagrams (`RecordDatum.RealisedAsT`, every generator but the unit), so no strand of the
reference closes off the boundary (Lemma 13.28: when every pattern variable is reached, the product needs no interior
regular cut). Realisation is closed under products and tensor products,
two-sided realisation also under adjoints, and changes of identifications are free; a change of word is
a structural diagram (associators and unitors, `RecordDatum.Struct`). Every term of the record is realised
(`RecordDatum.realisedAs_termOf`): its reference strands run from the boundary to the boundary through
products, passages, resolutions and unit insertions.

The same notions are stated for any family of generators on the words of the typed alphabet with their readings
and their two-sided ones (`RecordDatum.GenFamily`): the closure under products, tensor products, adjoints of
two-sided realisations and changes of identifications and of words holds for every family, and the constructions of
the reference tree hold in every family that contains the datum's generators (`GenFamily.Embeds`, transporting
diagrams by `RecordDatum.mapDiagram`). The datum's own notions are those of its family (`RecordDatum.datumFamily`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The datum's tensor kinds, with their fields read reducibly (`tensors`). -/
@[reducible] def tensorsR : DatumTensors where
  letters := R.letters
  letterDim := R.letterDim
  rdim := R.rdim
  dual := R.dual
  perms := R.Perms
  readerCount := R.readerCount
  coupons := R.coupons
  couponIn := R.couponIn
  couponOut := R.couponOut

/-- The reading of the datum's tensors on `tensorsR` (`tensorReading`). -/
def readingR : R.tensorsR.Reading := R.tensorReading

/-- The words of the typed alphabet of the datum. -/
abbrev TWord := Word (Option (Fin R.letters))

/-- The typed alphabet of the datum's tensors. -/
abbrev alph := DatumTensors.alphabet R.readingR

/-- The coordinates of a word. -/
abbrev IX (X : R.TWord) := Word.Index R.tensorsR.dim X

/-- The generators whose readings are two-sided for the regular restriction: all but the unit. -/
def twoGen {X Y : R.TWord} : R.alph.Gen X Y → Prop
  | .unit => False
  | _ => True

/-- **A complex matrix is the reading of a rooted typed diagram** of the datum's tensors: adjoints are
taken only of two-sided diagrams (no strand of the reference closes off the boundary). -/
def Realised {X Y : R.TWord} (M : Matrix (R.IX Y) (R.IX X) ℂ) : Prop :=
  ∃ D : Diagram R.alph.Gen X Y, D.Rooted R.twoGen ∧ R.alph.read' D = M

/-- **A complex matrix is the reading of a two-sided typed diagram** of the datum's tensors. -/
def RealisedT {X Y : R.TWord} (M : Matrix (R.IX Y) (R.IX X) ℂ) : Prop :=
  ∃ D : Diagram R.alph.Gen X Y, D.TwoSided R.twoGen ∧ R.alph.read' D = M

/-- **A matrix over the record field is realised** at the words `X`, `Y` with the identifications
`eX`, `eY` of their coordinates. -/
def RealisedAs {X Y : R.TWord} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (eX : R.IX X ≃ α) (eY : R.IX Y ≃ β) (M : Matrix β α L.K) : Prop :=
  R.Realised ((M.map L.complexEmbedding).submatrix eY eX)

/-- **A matrix over the record field is realised by a two-sided diagram.** -/
def RealisedAsT {X Y : R.TWord} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (eX : R.IX X ≃ α) (eY : R.IX Y ≃ β) (M : Matrix β α L.K) : Prop :=
  R.RealisedT ((M.map L.complexEmbedding).submatrix eY eX)

/-- **A change of word**: the permutation matrix of an equivalence of coordinates is the reading of
a two-sided diagram. -/
def Struct {X Y : R.TWord} (e : R.IX X ≃ R.IX Y) : Prop := R.RealisedT (ofEquiv e)

/-! ## Families of generators -/

/-- **A family of generators on the words of the datum's typed alphabet**: the generators between two words,
their complex readings, and the generators whose readings are two-sided. -/
structure GenFamily where
  Gen : R.TWord → R.TWord → Type
  read : ∀ {X Y : R.TWord}, Gen X Y → Word.Mat R.tensorsR.dim X Y
  two : ∀ {X Y : R.TWord}, Gen X Y → Prop

/-- The datum's own generators. -/
abbrev datumFamily : R.GenFamily where
  Gen := R.alph.Gen
  read g := R.alph.read g
  two g := R.twoGen g

/-- Diagrams of one family of generators mapped to another along a map of the generators. -/
def mapDiagram {G G' : R.TWord → R.TWord → Type} (φ : ∀ {X Y : R.TWord}, G X Y → G' X Y) :
    ∀ {X Y : R.TWord}, Diagram G X Y → Diagram G' X Y
  | _, _, .gen g => .gen (φ g)
  | _, _, .id X => .id X
  | _, _, .assoc X Y Z => .assoc X Y Z
  | _, _, .unitL X => .unitL X
  | _, _, .unitR X => .unitR X
  | _, _, .comp D E => .comp (mapDiagram φ D) (mapDiagram φ E)
  | _, _, .tensor D E => .tensor (mapDiagram φ D) (mapDiagram φ E)
  | _, _, .adjoint D => .adjoint (mapDiagram φ D)

/-- The permutation matrix of an equivalence, over the record field. -/
def permMat {α β : Type} [DecidableEq β] (f : α ≃ β) : Matrix β α L.K :=
  Matrix.of fun b a => if b = f a then 1 else 0

namespace GenFamily

variable {R} (G : R.GenFamily)

/-- The alphabet of a family of generators. -/
abbrev alphabet : Alphabet (Option (Fin R.letters)) := ⟨R.tensorsR.dim, G.Gen, G.read⟩

/-- **A complex matrix is the reading of a rooted diagram** of the family. -/
def Realised {X Y : R.TWord} (M : Matrix (R.IX Y) (R.IX X) ℂ) : Prop :=
  ∃ D : Diagram G.Gen X Y, D.Rooted G.two ∧ G.alphabet.read' D = M

/-- **A complex matrix is the reading of a two-sided diagram** of the family. -/
def RealisedT {X Y : R.TWord} (M : Matrix (R.IX Y) (R.IX X) ℂ) : Prop :=
  ∃ D : Diagram G.Gen X Y, D.TwoSided G.two ∧ G.alphabet.read' D = M

/-- **A matrix over the record field is realised in the family** at the words `X`, `Y` with the
identifications `eX`, `eY` of their coordinates. -/
def RealisedAs {X Y : R.TWord} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (eX : R.IX X ≃ α) (eY : R.IX Y ≃ β) (M : Matrix β α L.K) : Prop :=
  G.Realised ((M.map L.complexEmbedding).submatrix eY eX)

/-- **A matrix over the record field is realised by a two-sided diagram of the family.** -/
def RealisedAsT {X Y : R.TWord} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (eX : R.IX X ≃ α) (eY : R.IX Y ≃ β) (M : Matrix β α L.K) : Prop :=
  G.RealisedT ((M.map L.complexEmbedding).submatrix eY eX)

/-- **A change of word in the family.** -/
def Struct {X Y : R.TWord} (e : R.IX X ≃ R.IX Y) : Prop := G.RealisedT (ofEquiv e)

/-- **A family contains another**: a map of the generators keeping their readings and two-sidedness. -/
structure Embeds (G' : R.GenFamily) where
  map : ∀ {X Y : R.TWord}, G.Gen X Y → G'.Gen X Y
  read_map : ∀ {X Y : R.TWord} (g : G.Gen X Y), G'.read (map g) = G.read g
  two_map : ∀ {X Y : R.TWord} (g : G.Gen X Y), G.two g → G'.two (map g)

/-- Every family contains itself. -/
def Embeds.refl : G.Embeds G := ⟨fun g => g, fun _ => rfl, fun _ h => h⟩

variable {G} {G' : R.GenFamily}

/-- Reading a mapped diagram along an embedding of generator families gives the reading of the
diagram. -/
theorem read'_mapDiagram (ι : G.Embeds G') : ∀ {X Y : R.TWord} (D : Diagram G.Gen X Y),
    G'.alphabet.read' (mapDiagram R ι.map D) = G.alphabet.read' D
  | _, _, .gen g => ι.read_map g
  | _, _, .id _ => rfl
  | _, _, .assoc _ _ _ => rfl
  | _, _, .unitL _ => rfl
  | _, _, .unitR _ => rfl
  | _, _, .comp D E => by
      change G'.alphabet.read' (mapDiagram R ι.map E) * G'.alphabet.read' (mapDiagram R ι.map D) =
        G.alphabet.read' E * G.alphabet.read' D
      rw [read'_mapDiagram ι D, read'_mapDiagram ι E]
  | _, _, .tensor D E => by
      change G'.alphabet.read' (mapDiagram R ι.map D) ⊗ₖ G'.alphabet.read' (mapDiagram R ι.map E) =
        G.alphabet.read' D ⊗ₖ G.alphabet.read' E
      rw [read'_mapDiagram ι D, read'_mapDiagram ι E]
  | _, _, .adjoint D => by
      change (G'.alphabet.read' (mapDiagram R ι.map D))ᴴ = (G.alphabet.read' D)ᴴ
      rw [read'_mapDiagram ι D]

/-- Mapping a two-sided diagram along an embedding gives a two-sided diagram. -/
theorem twoSided_mapDiagram (ι : G.Embeds G') {X Y : R.TWord} {D : Diagram G.Gen X Y} (h : D.TwoSided G.two) :
    (mapDiagram R ι.map D).TwoSided G'.two := by
  induction h with
  | gen g hg => exact .gen _ (ι.two_map g hg)
  | id X => exact .id X
  | assoc X Y Z => exact .assoc X Y Z
  | unitL X => exact .unitL X
  | unitR X => exact .unitR X
  | comp _ _ ihD ihE => exact .comp ihD ihE
  | tensor _ _ ihD ihE => exact .tensor ihD ihE
  | adjoint _ ih => exact .adjoint ih

/-- Mapping a rooted diagram along an embedding gives a rooted diagram. -/
theorem rooted_mapDiagram (ι : G.Embeds G') {X Y : R.TWord} {D : Diagram G.Gen X Y} (h : D.Rooted G.two) :
    (mapDiagram R ι.map D).Rooted G'.two := by
  induction h with
  | two hD => exact .two (twoSided_mapDiagram ι hD)
  | gen g => exact .gen _
  | comp _ _ ihD ihE => exact .comp ihD ihE
  | tensor _ _ ihD ihE => exact .tensor ihD ihE

/-- **Realisations pass to a larger family.** -/
theorem Realised.map (ι : G.Embeds G') {X Y : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} (h : G.Realised M) :
    G'.Realised M := by
  obtain ⟨D, hD, rfl⟩ := h
  exact ⟨mapDiagram R ι.map D, rooted_mapDiagram ι hD, read'_mapDiagram ι D⟩

/-- Two-sided realised maps stay realised along an embedding of generator families. -/
theorem RealisedT.map (ι : G.Embeds G') {X Y : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} (h : G.RealisedT M) :
    G'.RealisedT M := by
  obtain ⟨D, hD, rfl⟩ := h
  exact ⟨mapDiagram R ι.map D, twoSided_mapDiagram ι hD, read'_mapDiagram ι D⟩

/-- Realised maps along reindexings stay realised along an embedding. -/
theorem RealisedAs.map (ι : G.Embeds G') {X Y : R.TWord} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K} (h : G.RealisedAs eX eY M) :
    G'.RealisedAs eX eY M :=
  Realised.map ι h

/-- Two-sided realised maps along reindexings stay realised along an embedding. -/
theorem RealisedAsT.map (ι : G.Embeds G') {X Y : R.TWord} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K} (h : G.RealisedAsT eX eY M) :
    G'.RealisedAsT eX eY M :=
  RealisedT.map ι h

/-- A two-sided realised map is realised. -/
theorem RealisedT.toRealised {X Y : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} (hM : G.RealisedT M) :
    G.Realised M := by
  obtain ⟨D, hD, rfl⟩ := hM
  exact ⟨D, .two hD, rfl⟩

/-- Realised maps are closed under composition. -/
theorem Realised.comp {X Y Z : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} {N : Matrix (R.IX Z) (R.IX Y) ℂ}
    (hM : G.Realised M) (hN : G.Realised N) : G.Realised (N * M) := by
  obtain ⟨D, hD, rfl⟩ := hM
  obtain ⟨E, hE, rfl⟩ := hN
  exact ⟨.comp D E, .comp hD hE, rfl⟩

/-- Realised maps are closed under tensor products. -/
theorem Realised.tensor {X Y Z W : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} {N : Matrix (R.IX W) (R.IX Z) ℂ}
    (hM : G.Realised M) (hN : G.Realised N) :
    G.Realised (X := .tensor X Z) (Y := .tensor Y W) (M ⊗ₖ N) := by
  obtain ⟨D, hD, rfl⟩ := hM
  obtain ⟨E, hE, rfl⟩ := hN
  exact ⟨.tensor D E, .tensor hD hE, rfl⟩

/-- Two-sided realised maps are closed under composition. -/
theorem RealisedT.comp {X Y Z : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} {N : Matrix (R.IX Z) (R.IX Y) ℂ}
    (hM : G.RealisedT M) (hN : G.RealisedT N) : G.RealisedT (N * M) := by
  obtain ⟨D, hD, rfl⟩ := hM
  obtain ⟨E, hE, rfl⟩ := hN
  exact ⟨.comp D E, .comp hD hE, rfl⟩

/-- Two-sided realised maps are closed under tensor products. -/
theorem RealisedT.tensor {X Y Z W : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} {N : Matrix (R.IX W) (R.IX Z) ℂ}
    (hM : G.RealisedT M) (hN : G.RealisedT N) :
    G.RealisedT (X := .tensor X Z) (Y := .tensor Y W) (M ⊗ₖ N) := by
  obtain ⟨D, hD, rfl⟩ := hM
  obtain ⟨E, hE, rfl⟩ := hN
  exact ⟨.tensor D E, .tensor hD hE, rfl⟩

/-- Two-sided realised maps are closed under conjugate transposition. -/
theorem RealisedT.adjoint {X Y : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} (hM : G.RealisedT M) :
    G.RealisedT Mᴴ := by
  obtain ⟨D, hD, rfl⟩ := hM
  exact ⟨.adjoint D, .adjoint hD, rfl⟩

variable (G)

/-- The identity is two-sided realised. -/
theorem realisedT_one (X : R.TWord) : G.RealisedT (1 : Matrix (R.IX X) (R.IX X) ℂ) := ⟨.id X, .id X, rfl⟩

/-- The reading of a generator is realised. -/
theorem realised_gen {X Y : R.TWord} (g : G.Gen X Y) : G.Realised (G.read g) := ⟨.gen g, .gen g, rfl⟩

/-- The reading of a two-sided generator is two-sided realised. -/
theorem realisedT_gen {X Y : R.TWord} (g : G.Gen X Y) (hg : G.two g) : G.RealisedT (G.read g) :=
  ⟨.gen g, .gen g hg, rfl⟩

/-- The identity reindexing is structural. -/
theorem Struct.refl (X : R.TWord) : G.Struct (Equiv.refl (R.IX X)) := by
  unfold Struct; rw [ofEquiv_refl]; exact G.realisedT_one X

/-- The associator reindexing is structural. -/
theorem Struct.assoc (X Y Z : R.TWord) :
    G.Struct (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
      (Equiv.prodAssoc (R.IX X) (R.IX Y) (R.IX Z)) := ⟨.assoc X Y Z, .assoc X Y Z, rfl⟩

/-- The left unitor reindexing is structural. -/
theorem Struct.unitL (X : R.TWord) :
    G.Struct (X := .tensor .empty X) (Y := X) (Equiv.uniqueProd (R.IX X) Unit) := ⟨.unitL X, .unitL X, rfl⟩

/-- The right unitor reindexing is structural. -/
theorem Struct.unitR (X : R.TWord) :
    G.Struct (X := .tensor X .empty) (Y := X) (Equiv.prodUnique (R.IX X) Unit) := ⟨.unitR X, .unitR X, rfl⟩

variable {G}

/-- Structural reindexings compose. -/
theorem Struct.trans {X Y Z : R.TWord} {e : R.IX X ≃ R.IX Y} {f : R.IX Y ≃ R.IX Z}
    (he : G.Struct e) (hf : G.Struct f) : G.Struct (e.trans f) := by
  unfold Struct; rw [← ofEquiv_trans]; exact he.comp hf

/-- The inverse of a structural reindexing is structural. -/
theorem Struct.symm {X Y : R.TWord} {e : R.IX X ≃ R.IX Y} (he : G.Struct e) : G.Struct e.symm := by
  unfold Struct; rw [← ofEquiv_adj]; exact he.adjoint

/-- Products of structural reindexings are structural. -/
theorem Struct.prod {X Y Z W : R.TWord} {e : R.IX X ≃ R.IX Y} {f : R.IX Z ≃ R.IX W}
    (he : G.Struct e) (hf : G.Struct f) : G.Struct (X := .tensor X Z) (Y := .tensor Y W) (e.prodCongr f) := by
  unfold Struct; rw [← ofEquiv_prod]; exact he.tensor hf

/-- Structural reindexings stay structural along an embedding of generator families. -/
theorem Struct.map (ι : G.Embeds G') {X Y : R.TWord} {e : R.IX X ≃ R.IX Y} (he : G.Struct e) : G'.Struct e :=
  RealisedT.map ι he

variable {α β γ δ α' β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype α'] [DecidableEq α']
  [Fintype β'] [DecidableEq β']

/-- Maps realised along reindexings compose. -/
theorem RealisedAs.comp {X Y Z : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {eZ : R.IX Z ≃ γ}
    {M : Matrix β α L.K} {N : Matrix γ β L.K} (hM : G.RealisedAs eX eY M) (hN : G.RealisedAs eY eZ N) :
    G.RealisedAs eX eZ (N * M) := by
  unfold RealisedAs at *
  have := hM.comp hN
  rwa [submatrix_mul_equiv, ← Matrix.map_mul] at this

/-- Maps realised along reindexings are closed under tensor products. -/
theorem RealisedAs.tensor {X Y Z W : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {eZ : R.IX Z ≃ γ}
    {eW : R.IX W ≃ δ} {M : Matrix β α L.K} {N : Matrix δ γ L.K}
    (hM : G.RealisedAs eX eY M) (hN : G.RealisedAs eZ eW N) :
    G.RealisedAs (X := .tensor X Z) (Y := .tensor Y W) (eX.prodCongr eZ) (eY.prodCongr eW) (M ⊗ₖ N) := by
  unfold RealisedAs at *
  have := hM.tensor hN
  convert this using 1
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply]

/-- A map two-sided realised along reindexings is realised along them. -/
theorem RealisedAsT.toRealisedAs {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K}
    (hM : G.RealisedAsT eX eY M) : G.RealisedAs eX eY M := RealisedT.toRealised hM

/-- Maps two-sided realised along reindexings compose. -/
theorem RealisedAsT.comp {X Y Z : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {eZ : R.IX Z ≃ γ}
    {M : Matrix β α L.K} {N : Matrix γ β L.K} (hM : G.RealisedAsT eX eY M) (hN : G.RealisedAsT eY eZ N) :
    G.RealisedAsT eX eZ (N * M) := by
  unfold RealisedAsT at *
  have := hM.comp hN
  rwa [submatrix_mul_equiv, ← Matrix.map_mul] at this

/-- Maps two-sided realised along reindexings are closed under tensor products. -/
theorem RealisedAsT.tensor {X Y Z W : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {eZ : R.IX Z ≃ γ}
    {eW : R.IX W ≃ δ} {M : Matrix β α L.K} {N : Matrix δ γ L.K}
    (hM : G.RealisedAsT eX eY M) (hN : G.RealisedAsT eZ eW N) :
    G.RealisedAsT (X := .tensor X Z) (Y := .tensor Y W) (eX.prodCongr eZ) (eY.prodCongr eW) (M ⊗ₖ N) := by
  unfold RealisedAsT at *
  have := hM.tensor hN
  convert this using 1
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply]

/-- **The adjoint of a two-sided realisation** is realised. -/
theorem RealisedAsT.adj (laws : R.Laws) {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β}
    {M : Matrix β α L.K} (hM : G.RealisedAsT eX eY M) : G.RealisedAsT eY eX (R.adj M) := by
  unfold RealisedAsT at *
  have := hM.adjoint
  convert this using 1
  ext a b
  simp [RecordDatum.adj, Matrix.conjTranspose_apply, laws.conj_embedding]

/-- **Changes of identification are free.** -/
theorem RealisedAs.reindex {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K}
    (hM : G.RealisedAs eX eY M) (f : β ≃ β') (g : α ≃ α') :
    G.RealisedAs (eX.trans g) (eY.trans f) (M.submatrix f.symm g.symm) := by
  unfold RealisedAs at *
  convert hM using 1
  ext a b
  simp

/-- Realisation along reindexings is preserved along equality of matrices. -/
theorem RealisedAs.congr {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M N : Matrix β α L.K}
    (hM : G.RealisedAs eX eY M) (h : M = N) : G.RealisedAs eX eY N := h ▸ hM

/-- Realisation along reindexings is preserved along equality of the reindexings. -/
theorem RealisedAs.congr_eq {X Y : R.TWord} {eX eX' : R.IX X ≃ α} {eY eY' : R.IX Y ≃ β}
    {M : Matrix β α L.K} (hM : G.RealisedAs eX eY M) (h₁ : eX = eX') (h₂ : eY = eY') :
    G.RealisedAs eX' eY' M := h₁ ▸ h₂ ▸ hM

/-- **A change of word realises a permutation matrix**: for a structural equivalence `e` of the
coordinates and identifications `eX`, `eY`, the permutation matrix of `eX⁻¹ e eY`. -/
theorem realisedAs_perm {X Y : R.TWord} {e : R.IX X ≃ R.IX Y} (he : G.Struct e) (eX : R.IX X ≃ α)
    (eY : R.IX Y ≃ β) : G.RealisedAs eX eY (permMat (eX.symm.trans (e.trans eY))) := by
  unfold RealisedAs
  suffices h : ((permMat (eX.symm.trans (e.trans eY))).map L.complexEmbedding).submatrix eY eX = ofEquiv e by
    rw [h]; exact he.toRealised
  ext y x
  simp only [permMat, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, ofEquiv_apply,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  by_cases h : y = e x
  · subst h; simp
  · rw [ite_eq_right (fun h' => h (eY.injective h')), ite_eq_right h, map_zero]

variable (G)

/-- A matrix that is the reindexed reading of a generator is realised along the reindexings. -/
theorem realisedAs_gen {X Y : R.TWord} (g : G.Gen X Y) (eX : R.IX X ≃ α) (eY : R.IX Y ≃ β)
    (M : Matrix β α L.K) (h : (M.map L.complexEmbedding).submatrix eY eX = G.read g) :
    G.RealisedAs eX eY M := by
  unfold RealisedAs; rw [h]; exact G.realised_gen g

/-- A matrix that is the reindexed reading of a two-sided generator is two-sided realised. -/
theorem realisedAsT_gen {X Y : R.TWord} (g : G.Gen X Y) (eX : R.IX X ≃ α) (eY : R.IX Y ≃ β)
    (M : Matrix β α L.K) (h : (M.map L.complexEmbedding).submatrix eY eX = G.read g) (hg : G.two g) :
    G.RealisedAsT eX eY M := by
  unfold RealisedAsT; rw [h]; exact G.realisedT_gen g hg

/-- The identity is two-sided realised along any reindexing. -/
theorem realisedAsT_one (X : R.TWord) (eX : R.IX X ≃ α) : G.RealisedAsT eX eX (1 : Matrix α α L.K) := by
  unfold RealisedAsT
  convert G.realisedT_one X using 1
  ext a b
  simp [Matrix.one_apply, eX.injective.eq_iff]

/-- The identity is realised along any reindexing. -/
theorem realisedAs_one (X : R.TWord) (eX : R.IX X ≃ α) : G.RealisedAs eX eX (1 : Matrix α α L.K) :=
  (G.realisedAsT_one X eX).toRealisedAs

variable {G}

/-- **A change of the input word keeps the matrix.** -/
theorem RealisedAs.wordIn {X X' Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K}
    (hM : G.RealisedAs eX eY M) {e : R.IX X' ≃ R.IX X} (he : G.Struct e) : G.RealisedAs (e.trans eX) eY M := by
  unfold RealisedAs at *
  have := he.toRealised.comp hM
  convert this using 1
  ext y x
  simp [Matrix.mul_apply, ofEquiv_apply]

/-- **A change of the output word keeps the matrix.** -/
theorem RealisedAs.wordOut {X Y Y' : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K}
    (hM : G.RealisedAs eX eY M) {e : R.IX Y ≃ R.IX Y'} (he : G.Struct e) :
    G.RealisedAs eX (e.symm.trans eY) M := by
  unfold RealisedAs at *
  have := hM.comp he.toRealised
  convert this using 1
  ext y x
  simp only [Matrix.mul_apply, ofEquiv_apply, Matrix.submatrix_apply, Matrix.map_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro z _ hz
    rw [ite_eq_right (fun h => hz (by rw [h, Equiv.symm_apply_apply])), zero_mul]
  · simp

/-- **Any identifications**: a realisation at some identifications is one at any others, with the
matrix read through the change. -/
theorem RealisedAs.ident {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K}
    (hM : G.RealisedAs eX eY M) (eX' : R.IX X ≃ α') (eY' : R.IX Y ≃ β') :
    G.RealisedAs eX' eY' (M.submatrix (eY'.symm.trans eY) (eX'.symm.trans eX)) := by
  unfold RealisedAs at *
  convert hM using 2
  ext b a
  simp

/-- **A change of identifications through equivalences of the coordinate types.** -/
theorem RealisedAs.ident_via {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K}
    (hM : G.RealisedAs eX eY M) {eX' : R.IX X ≃ α'} {eY' : R.IX Y ≃ β'} (f : β ≃ β') (g : α ≃ α')
    (hX : eX.trans g = eX') (hY : eY.trans f = eY') :
    G.RealisedAs eX' eY' (M.submatrix f.symm g.symm) :=
  (hM.reindex f g).congr_eq hX hY

end GenFamily

variable {R}

/-- A two-sided realised map is realised. -/
theorem RealisedT.toRealised {X Y : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} (hM : R.RealisedT M) :
    R.Realised M :=
  GenFamily.RealisedT.toRealised (G := R.datumFamily) hM

/-- Realised maps are closed under composition. -/
theorem Realised.comp {X Y Z : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} {N : Matrix (R.IX Z) (R.IX Y) ℂ}
    (hM : R.Realised M) (hN : R.Realised N) : R.Realised (N * M) :=
  GenFamily.Realised.comp (G := R.datumFamily) hM hN

/-- Realised maps are closed under tensor products. -/
theorem Realised.tensor {X Y Z W : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} {N : Matrix (R.IX W) (R.IX Z) ℂ}
    (hM : R.Realised M) (hN : R.Realised N) :
    R.Realised (X := .tensor X Z) (Y := .tensor Y W) (M ⊗ₖ N) :=
  GenFamily.Realised.tensor (G := R.datumFamily) hM hN

/-- Two-sided realised maps are closed under composition. -/
theorem RealisedT.comp {X Y Z : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} {N : Matrix (R.IX Z) (R.IX Y) ℂ}
    (hM : R.RealisedT M) (hN : R.RealisedT N) : R.RealisedT (N * M) :=
  GenFamily.RealisedT.comp (G := R.datumFamily) hM hN

/-- Two-sided realised maps are closed under tensor products. -/
theorem RealisedT.tensor {X Y Z W : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} {N : Matrix (R.IX W) (R.IX Z) ℂ}
    (hM : R.RealisedT M) (hN : R.RealisedT N) :
    R.RealisedT (X := .tensor X Z) (Y := .tensor Y W) (M ⊗ₖ N) :=
  GenFamily.RealisedT.tensor (G := R.datumFamily) hM hN

/-- Two-sided realised maps are closed under conjugate transposition. -/
theorem RealisedT.adjoint {X Y : R.TWord} {M : Matrix (R.IX Y) (R.IX X) ℂ} (hM : R.RealisedT M) :
    R.RealisedT Mᴴ :=
  GenFamily.RealisedT.adjoint (G := R.datumFamily) hM

/-- The identity is two-sided realised. -/
theorem realisedT_one (X : R.TWord) : R.RealisedT (1 : Matrix (R.IX X) (R.IX X) ℂ) := R.datumFamily.realisedT_one X

/-- The reading of a generator is realised. -/
theorem realised_gen {X Y : R.TWord} (g : R.alph.Gen X Y) : R.Realised (R.alph.read g) := R.datumFamily.realised_gen g

/-- The reading of a two-sided generator is two-sided realised. -/
theorem realisedT_gen {X Y : R.TWord} (g : R.alph.Gen X Y) (hg : R.twoGen g) : R.RealisedT (R.alph.read g) :=
  R.datumFamily.realisedT_gen g hg

/-! ## Changes of word -/

/-- The identity reindexing is structural. -/
theorem Struct.refl (X : R.TWord) : R.Struct (Equiv.refl (R.IX X)) := GenFamily.Struct.refl R.datumFamily X

/-- Structural reindexings compose. -/
theorem Struct.trans {X Y Z : R.TWord} {e : R.IX X ≃ R.IX Y} {f : R.IX Y ≃ R.IX Z}
    (he : R.Struct e) (hf : R.Struct f) : R.Struct (e.trans f) :=
  GenFamily.Struct.trans (G := R.datumFamily) he hf

/-- The inverse of a structural reindexing is structural. -/
theorem Struct.symm {X Y : R.TWord} {e : R.IX X ≃ R.IX Y} (he : R.Struct e) : R.Struct e.symm :=
  GenFamily.Struct.symm (G := R.datumFamily) he

/-- Products of structural reindexings are structural. -/
theorem Struct.prod {X Y Z W : R.TWord} {e : R.IX X ≃ R.IX Y} {f : R.IX Z ≃ R.IX W}
    (he : R.Struct e) (hf : R.Struct f) : R.Struct (X := .tensor X Z) (Y := .tensor Y W) (e.prodCongr f) :=
  GenFamily.Struct.prod (G := R.datumFamily) he hf

/-- The associator reindexing is structural. -/
theorem Struct.assoc (X Y Z : R.TWord) :
    R.Struct (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
      (Equiv.prodAssoc (R.IX X) (R.IX Y) (R.IX Z)) := GenFamily.Struct.assoc R.datumFamily X Y Z

/-- The left unitor reindexing is structural. -/
theorem Struct.unitL (X : R.TWord) :
    R.Struct (X := .tensor .empty X) (Y := X) (Equiv.uniqueProd (R.IX X) Unit) := GenFamily.Struct.unitL R.datumFamily X

/-- The right unitor reindexing is structural. -/
theorem Struct.unitR (X : R.TWord) :
    R.Struct (X := .tensor X .empty) (Y := X) (Equiv.prodUnique (R.IX X) Unit) := GenFamily.Struct.unitR R.datumFamily X

/-- Structural reindexings are preserved along equality. -/
theorem Struct.congr {X Y : R.TWord} {e f : R.IX X ≃ R.IX Y} (he : R.Struct e) (h : e = f) : R.Struct f :=
  h ▸ he

/-! ## Realisation over the record field -/

variable {α β γ δ α' β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype α'] [DecidableEq α']
  [Fintype β'] [DecidableEq β']

/-- Maps realised along reindexings compose. -/
theorem RealisedAs.comp {X Y Z : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {eZ : R.IX Z ≃ γ}
    {M : Matrix β α L.K} {N : Matrix γ β L.K} (hM : R.RealisedAs eX eY M) (hN : R.RealisedAs eY eZ N) :
    R.RealisedAs eX eZ (N * M) :=
  GenFamily.RealisedAs.comp (G := R.datumFamily) hM hN

/-- Maps realised along reindexings are closed under tensor products. -/
theorem RealisedAs.tensor {X Y Z W : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {eZ : R.IX Z ≃ γ}
    {eW : R.IX W ≃ δ} {M : Matrix β α L.K} {N : Matrix δ γ L.K}
    (hM : R.RealisedAs eX eY M) (hN : R.RealisedAs eZ eW N) :
    R.RealisedAs (X := .tensor X Z) (Y := .tensor Y W) (eX.prodCongr eZ) (eY.prodCongr eW) (M ⊗ₖ N) :=
  GenFamily.RealisedAs.tensor (G := R.datumFamily) hM hN

/-- A map two-sided realised along reindexings is realised along them. -/
theorem RealisedAsT.toRealisedAs {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K}
    (hM : R.RealisedAsT eX eY M) : R.RealisedAs eX eY M :=
  GenFamily.RealisedAsT.toRealisedAs (G := R.datumFamily) hM

/-- Maps two-sided realised along reindexings compose. -/
theorem RealisedAsT.comp {X Y Z : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {eZ : R.IX Z ≃ γ}
    {M : Matrix β α L.K} {N : Matrix γ β L.K} (hM : R.RealisedAsT eX eY M) (hN : R.RealisedAsT eY eZ N) :
    R.RealisedAsT eX eZ (N * M) :=
  GenFamily.RealisedAsT.comp (G := R.datumFamily) hM hN

/-- Maps two-sided realised along reindexings are closed under tensor products. -/
theorem RealisedAsT.tensor {X Y Z W : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {eZ : R.IX Z ≃ γ}
    {eW : R.IX W ≃ δ} {M : Matrix β α L.K} {N : Matrix δ γ L.K}
    (hM : R.RealisedAsT eX eY M) (hN : R.RealisedAsT eZ eW N) :
    R.RealisedAsT (X := .tensor X Z) (Y := .tensor Y W) (eX.prodCongr eZ) (eY.prodCongr eW) (M ⊗ₖ N) :=
  GenFamily.RealisedAsT.tensor (G := R.datumFamily) hM hN

/-- **The adjoint of a two-sided realisation** is realised. -/
theorem RealisedAsT.adj (laws : R.Laws) {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β}
    {M : Matrix β α L.K} (hM : R.RealisedAsT eX eY M) : R.RealisedAsT eY eX (R.adj M) :=
  GenFamily.RealisedAsT.adj (G := R.datumFamily) laws hM

/-- **Changes of identification are free.** -/
theorem RealisedAs.reindex {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K}
    (hM : R.RealisedAs eX eY M) (f : β ≃ β') (g : α ≃ α') :
    R.RealisedAs (eX.trans g) (eY.trans f) (M.submatrix f.symm g.symm) :=
  GenFamily.RealisedAs.reindex (G := R.datumFamily) hM f g

/-- Realisation along reindexings is preserved along equality of matrices. -/
theorem RealisedAs.congr {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M N : Matrix β α L.K}
    (hM : R.RealisedAs eX eY M) (h : M = N) : R.RealisedAs eX eY N := h ▸ hM

/-- Realisation along reindexings is preserved along equality of the reindexings. -/
theorem RealisedAs.congr_eq {X Y : R.TWord} {eX eX' : R.IX X ≃ α} {eY eY' : R.IX Y ≃ β}
    {M : Matrix β α L.K} (hM : R.RealisedAs eX eY M) (h₁ : eX = eX') (h₂ : eY = eY') :
    R.RealisedAs eX' eY' M := h₁ ▸ h₂ ▸ hM

/-- **A change of word realises a permutation matrix**: for a structural equivalence `e` of the
coordinates and identifications `eX`, `eY`, the permutation matrix of `eX⁻¹ e eY`. -/
theorem realisedAs_perm {X Y : R.TWord} {e : R.IX X ≃ R.IX Y} (he : R.Struct e) (eX : R.IX X ≃ α)
    (eY : R.IX Y ≃ β) : R.RealisedAs eX eY (permMat (eX.symm.trans (e.trans eY))) :=
  GenFamily.realisedAs_perm (G := R.datumFamily) he eX eY

/-- A matrix that is the reindexed reading of a generator is realised along the reindexings. -/
theorem realisedAs_gen {X Y : R.TWord} (g : R.alph.Gen X Y) (eX : R.IX X ≃ α) (eY : R.IX Y ≃ β)
    (M : Matrix β α L.K) (h : (M.map L.complexEmbedding).submatrix eY eX = R.alph.read g) :
    R.RealisedAs eX eY M :=
  R.datumFamily.realisedAs_gen g eX eY M h

/-- A matrix that is the reindexed reading of a two-sided generator is two-sided realised. -/
theorem realisedAsT_gen {X Y : R.TWord} (g : R.alph.Gen X Y) (eX : R.IX X ≃ α) (eY : R.IX Y ≃ β)
    (M : Matrix β α L.K) (h : (M.map L.complexEmbedding).submatrix eY eX = R.alph.read g) (hg : R.twoGen g) :
    R.RealisedAsT eX eY M :=
  R.datumFamily.realisedAsT_gen g eX eY M h hg

/-- The identity is two-sided realised along any reindexing. -/
theorem realisedAsT_one (X : R.TWord) (eX : R.IX X ≃ α) : R.RealisedAsT eX eX (1 : Matrix α α L.K) :=
  R.datumFamily.realisedAsT_one X eX

/-- The identity is realised along any reindexing. -/
theorem realisedAs_one (X : R.TWord) (eX : R.IX X ≃ α) : R.RealisedAs eX eX (1 : Matrix α α L.K) :=
  R.datumFamily.realisedAs_one X eX

/-- **A change of the input word keeps the matrix.** -/
theorem RealisedAs.wordIn {X X' Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K}
    (hM : R.RealisedAs eX eY M) {e : R.IX X' ≃ R.IX X} (he : R.Struct e) : R.RealisedAs (e.trans eX) eY M :=
  GenFamily.RealisedAs.wordIn (G := R.datumFamily) hM he

/-- **A change of the output word keeps the matrix.** -/
theorem RealisedAs.wordOut {X Y Y' : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K}
    (hM : R.RealisedAs eX eY M) {e : R.IX Y ≃ R.IX Y'} (he : R.Struct e) :
    R.RealisedAs eX (e.symm.trans eY) M :=
  GenFamily.RealisedAs.wordOut (G := R.datumFamily) hM he

/-- **Realisations of the datum are realisations in every family containing its generators.** -/
theorem RealisedAs.toFamily {G : R.GenFamily} (ι : R.datumFamily.Embeds G) {X Y : R.TWord} {eX : R.IX X ≃ α}
    {eY : R.IX Y ≃ β} {M : Matrix β α L.K} (hM : R.RealisedAs eX eY M) : G.RealisedAs eX eY M :=
  GenFamily.RealisedAs.map (G := R.datumFamily) ι hM

/-- Two-sided realisation in the datum family transfers to any family containing it. -/
theorem RealisedAsT.toFamily {G : R.GenFamily} (ι : R.datumFamily.Embeds G) {X Y : R.TWord} {eX : R.IX X ≃ α}
    {eY : R.IX Y ≃ β} {M : Matrix β α L.K} (hM : R.RealisedAsT eX eY M) : G.RealisedAsT eX eY M :=
  GenFamily.RealisedAsT.map (G := R.datumFamily) ι hM

/-- Structural reindexings in the datum family are structural in any family containing it. -/
theorem Struct.toFamily {G : R.GenFamily} (ι : R.datumFamily.Embeds G) {X Y : R.TWord} {e : R.IX X ≃ R.IX Y}
    (he : R.Struct e) : G.Struct e :=
  GenFamily.Struct.map (G := R.datumFamily) ι he

/-! ## The identifications and the generators -/

variable (R)

/-- The coordinates of the reference letter. -/
def eRef : R.IX (.letter none) ≃ R.Reg := Equiv.refl _

/-- The coordinates of a letter. -/
def eLet (a : Fin R.letters) : R.IX (.letter (some a)) ≃ Fin (R.letterDim a) := Equiv.refl _

/-- The coordinates of a word. -/
def eWord : (w : List (Fin R.letters)) → R.IX (listWord w) ≃ WordIdx R.letterDim w
  | [] => Equiv.refl _
  | a :: w => (R.eLet a).prodCongr (eWord w)

/-- The coordinates of `F(Y_w) = R ⊗ Y_w`. -/
def eF (w : List (Fin R.letters)) : R.IX (.tensor (.letter none) (listWord w)) ≃ R.Reg × WordIdx R.letterDim w :=
  (R.eRef).prodCongr (R.eWord w)

/-- The coordinates of `E F(Y_w) = (R ⊗ R) ⊗ Y_w`. -/
def eE (w : List (Fin R.letters)) :
    R.IX (.tensor (.tensor (.letter none) (.letter none)) (listWord w)) ≃ (R.Reg × R.Reg) × WordIdx R.letterDim w :=
  ((R.eRef).prodCongr (R.eRef)).prodCongr (R.eWord w)


/-- The reference identification is the identity. -/
@[simp] theorem eRef_apply (x : R.IX (.letter none)) : R.eRef x = x := rfl
/-- The inverse reference identification is the identity. -/
@[simp] theorem eRef_symm_apply (x : R.Reg) : R.eRef.symm x = x := rfl
/-- The letter identification is the identity. -/
@[simp] theorem eLet_apply (a : Fin R.letters) (x : R.IX (.letter (some a))) : R.eLet a x = x := rfl
/-- The inverse letter identification is the identity. -/
@[simp] theorem eLet_symm_apply (a : Fin R.letters) (x : Fin (R.letterDim a)) : (R.eLet a).symm x = x := rfl
/-- The word identification of the empty word is the identity. -/
@[simp] theorem eWord_nil_apply (x : R.IX (listWord ([] : List (Fin R.letters)))) : R.eWord [] x = x := rfl
/-- The inverse word identification of the empty word is the identity. -/
@[simp] theorem eWord_nil_symm_apply (x : WordIdx R.letterDim []) : (R.eWord []).symm x = x := rfl
/-- The word identification of `a :: w` keeps the head and identifies the tail. -/
@[simp] theorem eWord_cons_apply (a : Fin R.letters) (w : List (Fin R.letters))
    (x : Fin (R.letterDim a)) (y : R.IX (listWord w)) : R.eWord (a :: w) (x, y) = (x, R.eWord w y) := rfl
/-- The inverse word identification of `a :: w` keeps the head and identifies the tail. -/
@[simp] theorem eWord_cons_symm_apply (a : Fin R.letters) (w : List (Fin R.letters))
    (x : Fin (R.letterDim a)) (y : WordIdx R.letterDim w) :
    (R.eWord (a :: w)).symm (x, y) = (x, (R.eWord w).symm y) := rfl
/-- The identification of a framed word keeps the register and identifies the word. -/
@[simp] theorem eF_apply (w : List (Fin R.letters)) (x : R.IX (.letter none)) (y : R.IX (listWord w)) :
    R.eF w (x, y) = (x, R.eWord w y) := rfl
/-- The inverse identification of a framed word keeps the register and identifies the word. -/
@[simp] theorem eF_symm_apply (w : List (Fin R.letters)) (x : R.Reg) (y : WordIdx R.letterDim w) :
    (R.eF w).symm (x, y) = (x, (R.eWord w).symm y) := rfl
/-- The identification of a doubly framed word keeps the registers and identifies the word. -/
@[simp] theorem eE_apply (w : List (Fin R.letters)) (x x' : R.IX (.letter none)) (y : R.IX (listWord w)) :
    R.eE w ((x, x'), y) = ((x, x'), R.eWord w y) := rfl
/-- The inverse identification of a doubly framed word keeps the registers and identifies the word.
-/
@[simp] theorem eE_symm_apply (w : List (Fin R.letters)) (x x' : R.Reg) (y : WordIdx R.letterDim w) :
    (R.eE w).symm ((x, x'), y) = ((x, x'), (R.eWord w).symm y) := rfl

variable {R}

/-- The regular product is realised. -/
theorem realisedAs_mul : R.RealisedAs (X := .tensor (.letter none) (.letter none)) (Y := .letter none)
    ((R.eRef).prodCongr (R.eRef)) R.eRef R.mul :=
  realisedAs_gen (X := .tensor (.letter none) (.letter none)) (Y := .letter none) DatumTensors.Gen.mul _ _ _ rfl

/-- The unit is realised. -/
theorem realisedAs_unit : R.RealisedAs (X := .empty) (Y := .letter none) (Equiv.refl Unit) R.eRef
    (Matrix.of fun i (_ : Unit) => R.unit i) :=
  realisedAs_gen (X := .empty) (Y := .letter none) DatumTensors.Gen.unit _ _ _ rfl

/-- Every slot action is realised. -/
theorem realisedAs_slot (g : R.Perms) : R.RealisedAs (X := .letter none) (Y := .letter none)
    R.eRef R.eRef (R.slotAction g) :=
  realisedAs_gen (X := .letter none) (Y := .letter none) (DatumTensors.Gen.slot g) _ _ _ rfl

/-- The regular product is two-sided realised. -/
theorem realisedAsT_mul : R.RealisedAsT (X := .tensor (.letter none) (.letter none)) (Y := .letter none)
    ((R.eRef).prodCongr (R.eRef)) R.eRef R.mul :=
  realisedAsT_gen (X := .tensor (.letter none) (.letter none)) (Y := .letter none) DatumTensors.Gen.mul _ _ _ rfl
    trivial

/-- Every slot action is two-sided realised. -/
theorem realisedAsT_slot (g : R.Perms) : R.RealisedAsT (X := .letter none) (Y := .letter none)
    R.eRef R.eRef (R.slotAction g) :=
  realisedAsT_gen (X := .letter none) (Y := .letter none) (DatumTensors.Gen.slot g) _ _ _ rfl trivial

/-- The passage of every letter is realised. -/
theorem realisedAs_passage (a : Fin R.letters) :
    R.RealisedAs (X := .tensor (.letter none) (.letter (some a))) (Y := .tensor (.letter (some a)) (.letter none))
      ((R.eRef).prodCongr (R.eLet a)) ((R.eLet a).prodCongr (R.eRef)) (R.passage a) :=
  realisedAs_gen (X := .tensor (.letter none) (.letter (some a))) (Y := .tensor (.letter (some a)) (.letter none))
    (DatumTensors.Gen.passage (T := R.tensorsR) a) _ _ _ rfl

/-- The passage of every letter is two-sided realised. -/
theorem realisedAsT_passage (a : Fin R.letters) :
    R.RealisedAsT (X := .tensor (.letter none) (.letter (some a))) (Y := .tensor (.letter (some a)) (.letter none))
      ((R.eRef).prodCongr (R.eLet a)) ((R.eLet a).prodCongr (R.eRef)) (R.passage a) :=
  realisedAsT_gen (X := .tensor (.letter none) (.letter (some a))) (Y := .tensor (.letter (some a)) (.letter none))
    (DatumTensors.Gen.passage (T := R.tensorsR) a) _ _ _ rfl trivial

/-- Every reader is realised. -/
theorem realisedAs_reader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.RealisedAs (X := .tensor (.letter none) (.letter (some a))) (Y := .tensor (.letter none) (.letter (some a)))
      ((R.eRef).prodCongr (R.eLet a)) ((R.eRef).prodCongr (R.eLet a)) (R.reader a i) :=
  realisedAs_gen (X := .tensor (.letter none) (.letter (some a))) (Y := .tensor (.letter none) (.letter (some a)))
    (DatumTensors.Gen.reader (T := R.tensorsR) a i) _ _ _ rfl

/-- The word identification is the index equivalence. -/
theorem eWord_eq_indexEquiv : ∀ w : List (Fin R.letters), R.eWord w = R.indexEquiv w
  | [] => rfl
  | a :: w => by
      show (R.eLet a).prodCongr (R.eWord w) = (Equiv.refl _).prodCongr (R.indexEquiv w)
      rw [eWord_eq_indexEquiv w]
      rfl

/-- Every coupon is realised. -/
theorem realisedAs_coupon (k : Fin R.coupons) :
    R.RealisedAs (R.eWord (R.couponIn k)) (R.eWord (R.couponOut k)) (R.coupon k) := by
  rw [eWord_eq_indexEquiv, eWord_eq_indexEquiv]
  exact realisedAs_gen (DatumTensors.Gen.coupon (T := R.tensorsR) k) _ _ _ rfl

/-- Every cup is realised. -/
theorem realisedAs_cup (a : Fin R.letters) :
    R.RealisedAs (R.eWord []) (R.eWord [a, R.dual a]) (R.cup a) := by
  rw [eWord_eq_indexEquiv, eWord_eq_indexEquiv]
  exact realisedAs_gen (DatumTensors.Gen.cup (T := R.tensorsR) a) _ _ _ rfl

/-- Every cap is realised. -/
theorem realisedAs_cap (a : Fin R.letters) :
    R.RealisedAs (R.eWord [R.dual a, a]) (R.eWord []) (R.cap a) := by
  rw [eWord_eq_indexEquiv, eWord_eq_indexEquiv]
  exact realisedAs_gen (DatumTensors.Gen.cap (T := R.tensorsR) a) _ _ _ rfl

/-- **Any identifications**: a realisation at some identifications is one at any others, with the
matrix read through the change. -/
theorem RealisedAs.ident {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K}
    (hM : R.RealisedAs eX eY M) (eX' : R.IX X ≃ α') (eY' : R.IX Y ≃ β') :
    R.RealisedAs eX' eY' (M.submatrix (eY'.symm.trans eY) (eX'.symm.trans eX)) :=
  GenFamily.RealisedAs.ident (G := R.datumFamily) hM eX' eY'

/-- **A change of identifications through equivalences of the coordinate types.** -/
theorem RealisedAs.ident_via {X Y : R.TWord} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K}
    (hM : R.RealisedAs eX eY M) {eX' : R.IX X ≃ α'} {eY' : R.IX Y ≃ β'} (f : β ≃ β') (g : α ≃ α')
    (hX : eX.trans g = eX') (hY : eY.trans f = eY') :
    R.RealisedAs eX' eY' (M.submatrix f.symm g.symm) :=
  GenFamily.RealisedAs.ident_via (G := R.datumFamily) hM f g hX hY

/-! ## The passages through words -/

/-- **The passage through a word is a diagram**: successive passages through its letters. -/
theorem realisedAs_wordC : ∀ w : List (Fin R.letters),
    R.RealisedAs (X := .tensor (.letter none) (listWord w)) (Y := .tensor (listWord w) (.letter none))
      (R.eF w) ((R.eWord w).prodCongr R.eRef) (wordC (fun a => R.passage a) w)
  | [] => by
      have h := realisedAs_perm (R := R) (X := .tensor (.letter none) .empty) (Y := .tensor .empty (.letter none))
        ((Struct.unitR (R := R) (.letter none)).trans (Struct.unitL (.letter none)).symm) (R.eF []) ((R.eWord []).prodCongr R.eRef)
      refine h.congr ?_
      ext ⟨⟨⟩, r⟩ ⟨r', ⟨⟩⟩
      show (if ((PUnit.unit, r) : Unit × R.Reg) = ((), r') then (1 : L.K) else 0) = if r = r' then 1 else 0
      simp
  | a :: w => by
      have h1 := (((realisedAs_passage (R := R) a).tensor (realisedAs_one (R := R) (listWord w) (R.eWord w))).wordIn
        (Struct.assoc (R := R) (.letter none) (.letter (some a)) (listWord w)).symm).wordOut
        (Struct.assoc (R := R) (.letter (some a)) (.letter none) (listWord w))
      have h1v := h1.ident_via (eX' := R.eF (a :: w)) (eY' := (R.eLet a).prodCongr (R.eF w))
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
      have h2 := (realisedAs_one (R := R) (.letter (some a)) (R.eLet a)).tensor (realisedAs_wordC w)
      have h3 := (h1v.comp h2).wordOut (Struct.assoc (R := R) (.letter (some a)) (listWord w) (.letter none)).symm
      have h4 := h3.ident_via (eX' := R.eF (a :: w)) (eY' := (R.eWord (a :: w)).prodCongr R.eRef)
        (Equiv.prodAssoc _ _ _).symm (Equiv.refl _) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
      refine h4.congr ?_
      ext ⟨⟨ya, yw⟩, v⟩ ⟨u, za, zw⟩
      simp [wordC, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_comm]

/-- **The inverse passage through a word is a diagram.** -/
theorem realisedAs_wordCinv (laws : R.Laws) : ∀ w : List (Fin R.letters),
    R.RealisedAs (X := .tensor (listWord w) (.letter none)) (Y := .tensor (.letter none) (listWord w))
      ((R.eWord w).prodCongr R.eRef) (R.eF w) (wordCinv (fun a => R.adj (R.passage a)) w)
  | [] => by
      have h := realisedAs_perm (R := R) (X := .tensor .empty (.letter none)) (Y := .tensor (.letter none) .empty)
        ((Struct.unitL (R := R) (.letter none)).trans (Struct.unitR (.letter none)).symm) ((R.eWord []).prodCongr R.eRef)
        (R.eF [])
      refine h.congr ?_
      ext ⟨r', ⟨⟩⟩ ⟨⟨⟩, r⟩
      show (if ((r', PUnit.unit) : R.Reg × Unit) = (r, ()) then (1 : L.K) else 0) = if r' = r then 1 else 0
      simp
  | a :: w => by
      have h1 := ((realisedAs_one (R := R) (.letter (some a)) (R.eLet a)).tensor (realisedAs_wordCinv laws w)).wordIn
        (Struct.assoc (R := R) (.letter (some a)) (listWord w) (.letter none))
      have h1v := h1.ident_via (eX' := (R.eWord (a :: w)).prodCongr R.eRef) (eY' := (R.eLet a).prodCongr (R.eF w))
        (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
      have h2 := (((RealisedAsT.adj laws (realisedAsT_passage (R := R) a)).toRealisedAs).tensor (realisedAs_one (R := R) (listWord w) (R.eWord w))).wordIn
        (Struct.assoc (R := R) (.letter (some a)) (.letter none) (listWord w)).symm
      have h2' := h2.wordOut (Struct.assoc (R := R) (.letter none) (.letter (some a)) (listWord w))
      have h2v := h2'.ident_via (eX' := (R.eLet a).prodCongr (R.eF w)) (eY' := R.eF (a :: w))
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
      refine (h1v.comp h2v).congr ?_
      ext ⟨u, za, zw⟩ ⟨⟨ya, yw⟩, v⟩
      simp [wordCinv, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_comm]

/-- The passage of the datum through a word, and its inverse, are diagrams. -/
theorem realisedAs_wordPassage_c (laws : R.Laws) (w : List (Fin R.letters)) :
    R.RealisedAs (X := .tensor (.letter none) (listWord w)) (Y := .tensor (listWord w) (.letter none))
      (R.eF w) ((R.eWord w).prodCongr R.eRef) (wordPassage (R.refPassage laws) w).c := by
  rw [wordPassage_c]
  exact realisedAs_wordC w

/-- The inverse passage of every word is realised. -/
theorem realisedAs_wordPassage_cinv (laws : R.Laws) (w : List (Fin R.letters)) :
    R.RealisedAs (X := .tensor (listWord w) (.letter none)) (Y := .tensor (.letter none) (listWord w))
      ((R.eWord w).prodCongr R.eRef) (R.eF w) (wordPassage (R.refPassage laws) w).cinv := by
  rw [wordPassage_cinv]
  exact realisedAs_wordCinv laws w

/-! ## The constructions of the reference tree -/

/-- **The conjugate `c_V^{-1} (f ⊗ I) c_Y` of a realised map is realised.** -/
theorem realisedAs_conjugate (laws : R.Laws) {u v : List (Fin R.letters)}
    {f : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K} (hf : R.RealisedAs (R.eWord u) (R.eWord v) f) :
    R.RealisedAs (R.eF u) (R.eF v)
      (conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) f) := by
  unfold conjugate
  rw [Matrix.mul_assoc]
  exact ((realisedAs_wordPassage_c laws u).comp (hf.tensor (realisedAs_one (R := R) (.letter none) R.eRef))).comp
    (realisedAs_wordPassage_cinv laws v)

/-- **The left factor multiplied in** (`leftExtend`). -/
theorem realisedAs_leftExtend (laws : R.Laws) {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hX : R.RealisedAs (R.eF u) (R.eF v) X) :
    R.RealisedAs (R.eE u) (R.eF v) (leftExtend (R.regAlgebra laws) X) := by
  have h1 := (((realisedAs_one (R := R) (.letter none) R.eRef).tensor hX).wordIn
    (Struct.assoc (R := R) (.letter none) (.letter none) (listWord u))).wordOut
    (Struct.assoc (R := R) (.letter none) (.letter none) (listWord v)).symm
  have h1v := h1.ident_via (eX' := R.eE u) (eY' := ((R.eRef).prodCongr R.eRef).prodCongr (R.eWord v))
    (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  have h2 := realisedAs_mul.tensor (realisedAs_one (R := R) (listWord v) (R.eWord v))
  refine (h1v.comp h2).congr ?_
  ext ⟨i, y⟩ ⟨⟨a, b⟩, x⟩
  simp [leftExtend, regAlgebra, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]

/-- The unit inserted on the left: `b ↦ 1 ⊗ b`. -/
theorem realisedAs_insertUnitLeft (laws : R.Laws) :
    R.RealisedAs (X := .letter none) (Y := .tensor (.letter none) (.letter none)) R.eRef
      ((R.eRef).prodCongr R.eRef) (insertUnitLeft (R.regAlgebra laws)) := by
  have h := (realisedAs_unit.tensor (realisedAs_one (R := R) (.letter none) R.eRef)).wordIn
    (Struct.unitL (R := R) (.letter none)).symm
  have hv := h.ident_via (eX' := R.eRef) (eY' := (R.eRef).prodCongr R.eRef) (Equiv.refl _)
    (Equiv.uniqueProd R.Reg Unit) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  refine hv.congr ?_
  ext ⟨a, b⟩ c
  simp [insertUnitLeft, regAlgebra, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- **A map on `E F(Y)` read at the unit** (`atUnit`). -/
theorem realisedAs_atUnit (laws : R.Laws) {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) ((R.Reg × R.Reg) × WordIdx R.letterDim u) L.K}
    (hX : R.RealisedAs (R.eE u) (R.eF v) X) :
    R.RealisedAs (R.eF u) (R.eF v) (atUnit (R.regAlgebra laws) X) := by
  rw [atUnit_eq_mul]
  exact ((realisedAs_insertUnitLeft laws).tensor (realisedAs_one (R := R) (listWord u) (R.eWord u))).comp hX

/-- `π_g = m (I ⊗ α_g)`. -/
theorem pi_eq_mul (g : R.Perms) :
    R.pi g = R.mul * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.slotAction g) :=
  SymPlGH.Evaluation.Odd.Record.RecordDatum.pi_eq ..

/-- Every slot projection is realised. -/
theorem realisedAs_pi (g : R.Perms) :
    R.RealisedAs (X := .tensor (.letter none) (.letter none)) (Y := .letter none)
      ((R.eRef).prodCongr R.eRef) R.eRef (R.pi g) := by
  rw [pi_eq_mul]
  exact ((realisedAs_one (R := R) (.letter none) R.eRef).tensor (realisedAs_slot g)).comp realisedAs_mul

/-- Every slot projection is two-sided realised. -/
theorem realisedAsT_pi (g : R.Perms) :
    R.RealisedAsT (X := .tensor (.letter none) (.letter none)) (Y := .letter none)
      ((R.eRef).prodCongr R.eRef) R.eRef (R.pi g) := by
  rw [pi_eq_mul]
  exact ((realisedAsT_one (R := R) (.letter none) R.eRef).tensor (realisedAsT_slot g)).comp realisedAsT_mul

/-- **The resolution `Π_g = π_g^* π_g`.** -/
theorem realisedAs_resolution (laws : R.Laws) (g : R.Perms) :
    R.RealisedAs (X := .tensor (.letter none) (.letter none)) (Y := .tensor (.letter none) (.letter none))
      ((R.eRef).prodCongr R.eRef) ((R.eRef).prodCongr R.eRef) (R.resolution g) :=
  (realisedAs_pi g).comp (RealisedAsT.adj laws (realisedAsT_pi g)).toRealisedAs

/-- **The resolution inserted on the reference edge** (`resolve`). -/
theorem realisedAs_resolve (laws : R.Laws) (g : R.Perms) {u v : List (Fin R.letters)}
    {M : Matrix (R.Reg × WordIdx R.letterDim v) ((R.Reg × R.Reg) × WordIdx R.letterDim u) L.K}
    (hM : R.RealisedAs (R.eE u) (R.eF v) M) :
    R.RealisedAs (R.eE u) (R.eF v) (Expr.resolve (R.resolution g) M) := by
  unfold Expr.resolve
  exact ((realisedAs_resolution laws g).tensor (realisedAs_one (R := R) (listWord u) (R.eWord u))).comp hM

/-- **The composition rule** (`compNode`). -/
theorem realisedAs_compNode (laws : R.Laws) {u v w : List (Fin R.letters)}
    {Z : Matrix (R.Reg × WordIdx R.letterDim w) ((R.Reg × R.Reg) × WordIdx R.letterDim v) L.K}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) ((R.Reg × R.Reg) × WordIdx R.letterDim u) L.K}
    (hZ : R.RealisedAs (R.eE v) (R.eF w) Z) (hX : R.RealisedAs (R.eE u) (R.eF v) X) :
    R.RealisedAs (R.eE u) (R.eF w) (compNode (R.regAlgebra laws) Z X) := by
  have h1 := (((realisedAs_one (R := R) (.letter none) R.eRef).tensor (realisedAs_atUnit laws hX)).wordIn
    (Struct.assoc (R := R) (.letter none) (.letter none) (listWord u))).wordOut
    (Struct.assoc (R := R) (.letter none) (.letter none) (listWord v)).symm
  have h1v := h1.ident_via (eX' := R.eE u) (eY' := R.eE v)
    (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  refine (h1v.comp hZ).congr ?_
  ext ⟨i, y⟩ ⟨⟨a, b⟩, x⟩
  simp [compNode, atUnit, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- **The tensor rule at the unit** (`tensorConj`): the second branch carried past the first word by its
passage, the two maps applied, the passage undone. -/
theorem realisedAs_tensorConj (laws : R.Laws) {u v u' v' : List (Fin R.letters)}
    {Z : Matrix (R.Reg × WordIdx R.letterDim v) ((R.Reg × R.Reg) × WordIdx R.letterDim u) L.K}
    {X : Matrix (R.Reg × WordIdx R.letterDim v') ((R.Reg × R.Reg) × WordIdx R.letterDim u') L.K}
    (hZ : R.RealisedAs (R.eE u) (R.eF v) Z) (hX : R.RealisedAs (R.eE u') (R.eF v') X) :
    R.RealisedAs (X := .tensor (.letter none) (.tensor (listWord u) (listWord u')))
      (Y := .tensor (.letter none) (.tensor (listWord v) (listWord v')))
      ((R.eRef).prodCongr ((R.eWord u).prodCongr (R.eWord u')))
      ((R.eRef).prodCongr ((R.eWord v).prodCongr (R.eWord v')))
      (tensorConj (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) Z X) := by
  have s1 := (((realisedAs_wordPassage_c laws u).tensor (realisedAs_one (R := R) (listWord u') (R.eWord u'))).wordIn
    (Struct.assoc (R := R) (.letter none) (listWord u) (listWord u')).symm).wordOut
    (Struct.assoc (R := R) (listWord u) (.letter none) (listWord u'))
  have s1v := s1.ident_via (eX' := (R.eRef).prodCongr ((R.eWord u).prodCongr (R.eWord u')))
    (eY' := (R.eWord u).prodCongr (R.eF u'))
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  have s2 := (realisedAs_one (R := R) (listWord u) (R.eWord u)).tensor (realisedAs_atUnit laws hX)
  have s3 := ((((realisedAs_wordPassage_cinv laws u).comp (realisedAs_atUnit laws hZ)).tensor
    (realisedAs_one (R := R) (listWord v') (R.eWord v'))).wordIn
    (Struct.assoc (R := R) (listWord u) (.letter none) (listWord v')).symm).wordOut
    (Struct.assoc (R := R) (.letter none) (listWord v) (listWord v'))
  have s3v := s3.ident_via (eX' := (R.eWord u).prodCongr (R.eF v'))
    (eY' := (R.eRef).prodCongr ((R.eWord v).prodCongr (R.eWord v')))
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  refine ((s1v.comp s2).comp s3v).congr ?_
  ext ⟨i, y, y'⟩ ⟨b, x, x'⟩
  simp only [tensorConj, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.of_apply, Equiv.prodAssoc_symm_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  refine Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => Finset.sum_congr rfl fun x₅ _ => ?_
  ring

/-! ## Concatenated words -/

variable (R) in
/-- The coordinates of two words side by side as those of their concatenation (associators and the left
unitor). -/
def appS : (u u' : List (Fin R.letters)) → R.IX (.tensor (listWord u) (listWord u')) ≃ R.IX (listWord (u ++ u'))
  | [], u' => Equiv.uniqueProd (R.IX (listWord u')) Unit
  | a :: u, u' => (Equiv.prodAssoc (R.IX (.letter (some a))) (R.IX (listWord u)) (R.IX (listWord u'))).trans
      ((Equiv.refl (R.IX (.letter (some a)))).prodCongr (appS u u'))

/-- The append identification of two words is structural. -/
theorem struct_appS : ∀ u u' : List (Fin R.letters), R.Struct (R.appS u u')
  | [], u' => Struct.unitL (listWord u')
  | a :: u, u' => (Struct.assoc (.letter (some a)) (listWord u) (listWord u')).trans
      ((Struct.refl (.letter (some a))).prod (struct_appS u u'))

/-- The append identification is compatible with the append equivalence. -/
theorem appS_compat : ∀ u u' : List (Fin R.letters),
    (R.appS u u').trans (R.eWord (u ++ u')) = ((R.eWord u).prodCongr (R.eWord u')).trans (appendEquiv R.letterDim u u').symm
  | [], u' => Equiv.ext fun _ => rfl
  | a :: u, u' => by
      have ih := appS_compat u u'
      refine Equiv.ext fun p => ?_
      have hp := congrArg (fun e : R.IX (.tensor (listWord u) (listWord u')) ≃ WordIdx R.letterDim (u ++ u') => e (p.1.2, p.2)) ih
      exact Prod.ext rfl hp

/-- **A change from two words side by side to their concatenation at the input of `F(·)`.** -/
theorem RealisedAs.append_in {Y : R.TWord} {β : Type} [Fintype β] [DecidableEq β] {u u' : List (Fin R.letters)}
    {eY : R.IX Y ≃ β} {M : Matrix β (R.Reg × (WordIdx R.letterDim u × WordIdx R.letterDim u')) L.K}
    (hM : R.RealisedAs (X := .tensor (.letter none) (.tensor (listWord u) (listWord u')))
      ((R.eRef).prodCongr ((R.eWord u).prodCongr (R.eWord u'))) eY M) :
    R.RealisedAs (R.eF (u ++ u')) eY
      (M.submatrix id ((Equiv.refl R.Reg).prodCongr (appendEquiv R.letterDim u u'))) := by
  have h := hM.wordIn (((Struct.refl (R := R) (.letter none)).prod (struct_appS u u')).symm)
  have hv := h.ident_via (eX' := R.eF (u ++ u')) (eY' := eY) (Equiv.refl _)
    ((Equiv.refl R.Reg).prodCongr (appendEquiv R.letterDim u u').symm) ?_ (Equiv.ext fun _ => rfl)
  · exact hv
  · refine Equiv.ext fun p => Prod.ext rfl ?_
    have := congrArg (fun e : R.IX (.tensor (listWord u) (listWord u')) ≃ WordIdx R.letterDim (u ++ u') =>
      e ((R.appS u u').symm p.2)) (appS_compat u u')
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at this
    exact this.symm

/-- **A change from two words side by side to their concatenation at the output of `F(·)`.** -/
theorem RealisedAs.append_out {X : R.TWord} {α : Type} [Fintype α] [DecidableEq α] {v v' : List (Fin R.letters)}
    {eX : R.IX X ≃ α} {M : Matrix (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v')) α L.K}
    (hM : R.RealisedAs (Y := .tensor (.letter none) (.tensor (listWord v) (listWord v')))
      eX ((R.eRef).prodCongr ((R.eWord v).prodCongr (R.eWord v'))) M) :
    R.RealisedAs eX (R.eF (v ++ v'))
      (M.submatrix ((Equiv.refl R.Reg).prodCongr (appendEquiv R.letterDim v v')) id) := by
  have h := hM.wordOut ((Struct.refl (R := R) (.letter none)).prod (struct_appS v v'))
  have hv := h.ident_via (eX' := eX) (eY' := R.eF (v ++ v'))
    ((Equiv.refl R.Reg).prodCongr (appendEquiv R.letterDim v v').symm) (Equiv.refl _) (Equiv.ext fun _ => rfl) ?_
  · exact hv
  · refine Equiv.ext fun p => Prod.ext rfl ?_
    have := congrArg (fun e : R.IX (.tensor (listWord v) (listWord v')) ≃ WordIdx R.letterDim (v ++ v') =>
      e ((R.appS v v').symm p.2)) (appS_compat v v')
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at this
    exact this.symm

/-! ## The leaves -/

/-- The reader of a letter on the one-letter word. -/
theorem realisedAs_wordReader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.RealisedAs (R.eF [a]) (R.eF [a]) (R.wordReader a i) := by
  have h := ((realisedAs_reader (R := R) a i).wordIn
    ((Struct.refl (R := R) (.letter none)).prod (Struct.unitR (.letter (some a))))).wordOut
    ((Struct.refl (R := R) (.letter none)).prod (Struct.unitR (.letter (some a)))).symm
  have hv := h.ident_via (eX' := R.eF [a]) (eY' := R.eF [a])
    ((Equiv.refl R.Reg).prodCongr (Equiv.prodPUnit _).symm) ((Equiv.refl R.Reg).prodCongr (Equiv.prodPUnit _).symm)
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  exact hv.congr rfl

/-- Transport of a realisation along equalities of the letter words and a heterogeneous equality of the
matrices. -/
theorem RealisedAs.ofHEq {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K}
    {M' : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') L.K} (h : HEq M M')
    (hM' : R.RealisedAs (R.eWord u') (R.eWord v') M') : R.RealisedAs (R.eWord u) (R.eWord v) M := by
  subst hu; subst hv
  cases h
  exact hM'

/-- **The coupons of the signature are realised**: the coupons of the datum, the cups and the caps. -/
theorem realisedAs_signatureMat (k : Fin R.signature.coupons) :
    R.RealisedAs (R.eWord (R.signature.input k)) (R.eWord (R.signature.output k)) (R.signatureMat k) := by
  by_cases h1 : k.val < R.coupons
  · exact RealisedAs.ofHEq (by simp [signature, h1]) (by simp [signature, h1])
      (R.signatureMat_heq_coupon k h1) (realisedAs_coupon _)
  · by_cases h2 : k.val < R.coupons + R.letters
    · exact RealisedAs.ofHEq (by simp [signature, h1, h2]) (by simp [signature, h1, h2])
        (R.signatureMat_heq_cup k h1 h2) (realisedAs_cup _)
    · exact RealisedAs.ofHEq (by simp [signature, h1, h2]) (by simp [signature, h1, h2])
        (R.signatureMat_heq_cap k h1 h2) (realisedAs_cap _)

/-! ## The terms of the record -/

/-- **Every term of a plane expression over the datum is the reading of a typed diagram of the datum's
tensors** (Theorem 15.22 and Lemma 14.35), at every labelling, in the coordinates of `E F(Y_u)` and `F(Y_v)`. -/
theorem realisedAs_term_coupon (laws : R.Laws) (k : Fin R.signature.coupons) (g : R.Perms) :
    R.RealisedAs (R.eE (R.signature.input k)) (R.eF (R.signature.output k))
      (Expr.resolve (R.resolution g) (leftExtend (R.regAlgebra laws)
        (conjugate (wordPassage (R.refPassage laws) (R.signature.input k))
          (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k)))) :=
  realisedAs_resolve laws g (realisedAs_leftExtend laws (realisedAs_conjugate laws (realisedAs_signatureMat k)))

/-- The term of an identity is realised. -/
theorem realisedAs_term_id (laws : R.Laws) (w : List (Fin R.letters)) (g : R.Perms) :
    R.RealisedAs (R.eE w) (R.eF w) (Expr.resolve (R.resolution g) (leftExtend (R.regAlgebra laws)
        (conjugate (wordPassage (R.refPassage laws) w) (wordPassage (R.refPassage laws) w) 1))) :=
  realisedAs_resolve laws g (realisedAs_leftExtend laws
    (realisedAs_conjugate laws (realisedAs_one (R := R) (listWord w) (R.eWord w))))

/-- The term of a reader is realised. -/
theorem realisedAs_term_read (laws : R.Laws) (a : Fin R.letters) (g : R.Perms) (i : Fin (R.readerCount a)) :
    R.RealisedAs (R.eE [a]) (R.eF [a]) (Expr.resolve (R.resolution g)
        (leftExtend (R.regAlgebra laws) (R.wordReader a i))) :=
  realisedAs_resolve laws g (realisedAs_leftExtend laws (realisedAs_wordReader a i))

/-- The left extension of a concatenated word is reindexed along the append equivalence. -/
theorem leftExtend_append (A : RegAlgebra R.Reg L.K) {u v u' v' : List (Fin R.letters)}
    (T : Matrix (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v'))
      (R.Reg × (WordIdx R.letterDim u × WordIdx R.letterDim u')) L.K) :
    leftExtend A ((T.submatrix id ((Equiv.refl R.Reg).prodCongr (appendEquiv R.letterDim u u'))).submatrix
        ((Equiv.refl R.Reg).prodCongr (appendEquiv R.letterDim v v')) id) =
      (leftExtend A T).submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')) := by
  ext p q
  rfl

/-- The term of a tensor product is realised. -/
theorem realisedAs_term_tensor (laws : R.Laws) {u v u' v' : List (Fin R.letters)} (g : R.Perms)
    {Z : Matrix (R.Reg × WordIdx R.letterDim v) ((R.Reg × R.Reg) × WordIdx R.letterDim u) L.K}
    {X : Matrix (R.Reg × WordIdx R.letterDim v') ((R.Reg × R.Reg) × WordIdx R.letterDim u') L.K}
    (hZ : R.RealisedAs (R.eE u) (R.eF v) Z) (hX : R.RealisedAs (R.eE u') (R.eF v') X) :
    R.RealisedAs (R.eE (u ++ u')) (R.eF (v ++ v')) (Expr.resolve (R.resolution g)
        ((tensorNode (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) Z X).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v v'))
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')))) := by
  have h0 := realisedAs_tensorConj laws hZ hX
  have h1 := RealisedAs.append_in h0
  have h2 := RealisedAs.append_out h1
  have h3 := realisedAs_leftExtend laws h2
  rw [leftExtend_append] at h3
  exact realisedAs_resolve laws g h3

/-- **Every term of a plane expression over the datum is the reading of a typed diagram of the datum's
tensors** (Theorem 15.22 and Lemma 14.35), at every labelling, in the coordinates of `E F(Y_u)` and `F(Y_v)`. -/
theorem realisedAs_termOf (laws : R.Laws) : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e), R.RealisedAs (R.eE u) (R.eF v) (R.termOf laws e ℓ)
  | _, _, .coupon k, g => realisedAs_term_coupon laws k g
  | _, _, .id w, g => realisedAs_term_id laws w g
  | _, _, .read a, ℓ => realisedAs_term_read laws a ℓ.1 ℓ.2
  | _, _, .comp f g, ℓ => realisedAs_resolve laws ℓ.1
      (realisedAs_compNode laws (realisedAs_termOf laws g ℓ.2.2) (realisedAs_termOf laws f ℓ.2.1))
  | _, _, .tensor f g, ℓ =>
      realisedAs_term_tensor laws ℓ.1 (realisedAs_termOf laws f ℓ.2.1) (realisedAs_termOf laws g ℓ.2.2)

/-- **Every value at the unit of a labelled term is the reading of a typed diagram** (`unitOf`). -/
theorem realisedAs_unitOf (laws : R.Laws) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : R.RealisedAs (R.eF u) (R.eF v) (R.unitOf laws e ℓ) :=
  realisedAs_atUnit laws (realisedAs_termOf laws e ℓ)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
