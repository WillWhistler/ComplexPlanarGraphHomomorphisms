module

public import SymPlGH.Hardness.Sorted.PumpLabelEdge
public import SymPlGH.Hardness.Sorted.CyclesTiedSplit
public import SymPlGH.Hardness.Sorted.CyclesSubstitute
public import SymPlGH.Hardness.Ordinary.CoefficientAccess
public import SymPlGH.Hardness.Ordinary.FieldDescentAccess

/-!
# (Section 28): base access over the palette field

See Section 28. The physical data of a
drawn palette live over an exact field `E` containing the palette field `F`
compatibly with the complex embeddings. A palette over `E` whose left
signatures read as drawn atoms has access (`atomPaletteAccess_overField`).
For base access the tied edges and the zero binary of a base palette are
split into series compositions of two zero-free tied edges
(`Cycles.baseTied_split`); drawn data provide the atoms, mirrors and eq3 as
drawn atoms and the zero-free factors as physical labels read on the root
block (`DrawnBaseData`); the palette of their readings has access
(`atomPaletteAccess_of_entries`), realizes every base tensor through the
plane series gadget, and access descends to `F`
(`baseAccess_of_atomData`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel SymPlGH.HolantNetwork
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Sorted.Compress SymPlGH.Bridge
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical ComplexConjugate

variable {h : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F₁ : ExactFieldPresentation} {e : ℕ}
  {pal : ℕ → Set (Cycles.Tensor e)} (P : PumpAtomData host F₁ pal)

omit P in
/-- A base tensor that is an atom, a mirror of an atom, or eq3. -/
def AtomBaseTensor (pal : ℕ → Set (Cycles.Tensor e)) (n : ℕ) (f : Cycles.Tensor e) : Prop :=
  f ∈ pal n ∨ (∃ f₀ ∈ pal n, f = fun l => conj (f₀ l.reverse)) ∨ (n = 3 ∧ f = Cycles.eq3)

omit P in
/-- A tied edge whose tied table has no zero entry, with weights in `S`. -/
def ZeroFreeTied {G : Type} (group : Fin e → G) (S : Subfield ℂ) (n : ℕ) (f : Cycles.Tensor e) :
    Prop :=
  n = 2 ∧ ∃ w : G → Bool → ℂ, (∀ g t, w g t ∈ S) ∧ (∀ j, Cycles.tiedPrimal w j ≠ 0) ∧
    f = Cycles.ofBinary (Cycles.tiedEdge group w)

omit P in
/-- **Drawn data for the base tensors** (for Theorem 28.1): every finite family of
atoms, mirrors, eq3 and zero-free tied edges with weights in the complex
values of `F` is drawn by one pump atom datum over an exact field `E`
containing `F` compatibly with the complex embeddings, whose cube is `cube`,
whose binary palette reduces to the host on undirected plane graphs of zero
tally and whose root block holds a colour: the atoms, mirrors and eq3 as
drawn atoms, and each zero-free tied edge as a physical label read, on the
root block, as a nonzero constant times the tied edge at the cube colours. -/
def DrawnBaseData {G : Type} (host : SymPlGH.GHStatement.Presentation h) (group : Fin e → G)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) {d : ℕ} (cube : Fin d ≃ Cube e) :
    Prop :=
  ∀ (m : ℕ) (L : Fin m → (_ : ℕ) × Cycles.Tensor e),
    (∀ i, AtomBaseTensor pal (L i).1 (L i).2 ∨
      ZeroFreeTied group F.complexEmbedding.fieldRange (L i).1 (L i).2) →
    ∃ (E : ExactFieldPresentation) (new : F.K →ₐ[ℚ] E.K) (pal₁ : ℕ → Set (Cycles.Tensor e))
      (P : PumpAtomData host E pal₁) (hd : P.d = d),
      (∀ z, E.complexEmbedding (new z) = F.complexEmbedding z) ∧
      (∀ y, cube (Fin.cast hd y) = P.cube y) ∧
      BinaryPaletteAccessOn (UndirectedTallyPlaneValid (fun _ : Fin P.b => (0 : ℤ))) host E P.M ∧
      (∃ c₀, P.blockOf c₀ = .inl P.l₀) ∧
      ∀ i,
        (AtomBaseTensor pal (L i).1 (L i).2 → Nonempty (P.Atom (L i).1 (L i).2)) ∧
        (ZeroFreeTied group F.complexEmbedding.fieldRange (L i).1 (L i).2 →
          ∃ (pl : Fin P.b) (c : E.K), c ≠ 0 ∧
            ∀ y y' : P.BlockColour,
              E.complexEmbedding (P.M pl y.1 y'.1) =
                E.complexEmbedding c * (L i).2 [P.cube (P.cubeColour y), P.cube (P.cubeColour y')])

omit P in
/-- The preimage of a complex number under the complex embedding (zero off
the image). -/
def liftValue (F : ExactFieldPresentation) (z : ℂ) : F.K :=
  if hz : ∃ x, F.complexEmbedding x = z then hz.choose else 0

omit P in
/-- The lift of a value in the range of the embedding embeds to that value. -/
theorem liftValue_spec (F : ExactFieldPresentation) {z : ℂ} (hz : ∃ x, F.complexEmbedding x = z) :
    F.complexEmbedding (liftValue F z) = z := by
  unfold liftValue
  simp only [hz, ↓reduceDIte]
  exact hz.choose_spec

omit P in
/-- The signature on the cube colours reading a tensor. -/
def readSignature (F : ExactFieldPresentation) {d : ℕ} (cube : Fin d ≃ Cube e) (n : ℕ)
    (f : Cycles.Tensor e) : SymPlGH.Statement.Signature F.K d where
  arity := n
  table y := liftValue F (f (List.ofFn fun p => cube (y p)))

omit P in
/-- The read signature of a tensor with embedded values reads as the tensor on cube colours. -/
theorem readSignature_read (F : ExactFieldPresentation) {d : ℕ} (cube : Fin d ≃ Cube e) (n : ℕ)
    (f : Cycles.Tensor e)
    (hf : ∀ y : Fin n → Fin d, ∃ x, F.complexEmbedding x = f (List.ofFn fun p => cube (y p)))
    (y : Fin n → Fin d) :
    F.complexEmbedding ((readSignature F cube n f).table y) = f (List.ofFn fun p => cube (y p)) :=
  liftValue_spec F (hf y)

omit P in
/-- The list of a cast tuple is the list of the tuple. -/
theorem list_ofFn_comp_cast {α : Type} {m n : ℕ} (h : m = n) (g : Fin n → α) :
    List.ofFn (g ∘ Fin.cast h) = List.ofFn g := by
  subst h
  rfl

/-- A drawn atom gives a physical left signature compressing to a nonzero
multiple of the signature reading its tensor. -/
theorem exists_entry_atom {n : ℕ} {f : Cycles.Tensor e} (A : P.Atom n f)
    (hf : ∀ y : Fin n → Fin P.d, ∃ x, F₁.complexEmbedding x = f (List.ofFn fun p => P.cube (y p))) :
    ∃ (E' : P.PhysEntry) (c : F₁.K) (hE : E'.sig.arity = (readSignature F₁ P.cube n f).arity),
      c ≠ 0 ∧ ∀ y : Fin E'.sig.arity → Fin P.d,
        (compressSignature P.kappa
          (restrictDomainSignature (fun y => (P.blockEquiv y).val) E'.sig)).table y =
          c * (readSignature F₁ P.cube n f).table (y ∘ Fin.cast hE.symm) := by
  refine ⟨atomEntry P A, atomScalar P A, A.arity, atomScalar_ne P A, fun y => ?_⟩
  refine compressed_atom_eq P A _ A.arity (fun y => ?_) y
  exact (readSignature_read F₁ P.cube n f hf _).trans
    (congrArg f (list_ofFn_comp_cast _ (fun p => P.cube (y p))))

/-- A label read on the root block as a nonzero constant times a binary gives
a physical left signature compressing to a nonzero multiple of the signature
reading the binary. -/
theorem exists_entry_label (c₀ : Fin (P.l + P.r)) {n : ℕ} (hn : n = 2) {f : Cycles.Tensor e}
    (pl : Fin P.b) (c : F₁.K) (hc : c ≠ 0)
    (hL : ∀ u v : P.BlockColour, F₁.complexEmbedding (P.M pl u.1 v.1) =
      F₁.complexEmbedding c * f [P.cube (P.cubeColour u), P.cube (P.cubeColour v)])
    (hf : ∀ y : Fin n → Fin P.d, ∃ x, F₁.complexEmbedding x = f (List.ofFn fun p => P.cube (y p))) :
    ∃ (E' : P.PhysEntry) (c' : F₁.K) (hE : E'.sig.arity = (readSignature F₁ P.cube n f).arity),
      c' ≠ 0 ∧ ∀ y : Fin E'.sig.arity → Fin P.d,
        (compressSignature P.kappa
          (restrictDomainSignature (fun y => (P.blockEquiv y).val) E'.sig)).table y =
          c' * (readSignature F₁ P.cube n f).table (y ∘ Fin.cast hE.symm) := by
  subst hn
  refine ⟨labelEntry P pl, c * ((P.w P.tag₀ * P.a : ℕ) : F₁.K) ^ 2, rfl,
    mul_ne_zero hc (pow_ne_zero _ (blockCount_ne P c₀)), fun y => ?_⟩
  exact compressed_label_eq P pl c f hL (readSignature F₁ P.cube 2 f) rfl
    (fun y => readSignature_read F₁ P.cube 2 f hf _) y

/-- **Access for a palette of read physical left signatures** on the bit
labels: every left signature is, up to a nonzero constant, the compression of
a restricted physical left signature, and the right signatures are identity
binaries. -/
theorem atomPaletteAccess_of_entries
    (access : BinaryPaletteAccessOn (UndirectedTallyPlaneValid (fun _ : Fin P.b => (0 : ℤ))) host F₁ P.M)
    (c₀ : Fin (P.l + P.r)) (hc₀ : P.blockOf c₀ = .inl P.l₀) {m : ℕ}
    (sig : Fin m → SymPlGH.Statement.Signature F₁.K P.d)
    (right : List (SymPlGH.Statement.Signature F₁.K P.d))
    (hent : ∀ i, ∃ (E' : P.PhysEntry) (c : F₁.K) (hE : E'.sig.arity = (sig i).arity),
      c ≠ 0 ∧ ∀ y : Fin E'.sig.arity → Fin P.d,
        (compressSignature P.kappa
          (restrictDomainSignature (fun y => (P.blockEquiv y).val) E'.sig)).table y =
          c * (sig i).table (y ∘ Fin.cast hE.symm))
    (hright : ∀ σ ∈ right, ∃ h : σ.arity = 2,
      ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host
      (Cycles.exactPresentation F₁ ⟨List.ofFn sig, right⟩) := by
  choose ent scal harity hscal heq using hent
  let palT : SymPlGH.Statement.Palette F₁.K P.d := ⟨List.ofFn sig, right⟩
  have hget : ∀ i : Fin palT.left.length, palT.left.get i = sig (Fin.cast List.length_ofFn i) :=
    fun i => List.get_ofFn sig i
  refine atomPaletteAccess_entryPalette P access c₀ hc₀ palT
    (fun i => ent (Fin.cast List.length_ofFn i)) (fun i => scal (Fin.cast List.length_ofFn i))
    (fun i => hscal (Fin.cast List.length_ofFn i))
    (fun i => (harity (Fin.cast List.length_ofFn i)).trans
      ((congrArg SymPlGH.Statement.Signature.arity (hget i)).symm)) (fun i y => ?_) hright
  rw [heq]
  congr 1
  exact signatureTable_cast_congr' _ _ (hget i).symm (harity _)
    ((harity _).trans (congrArg SymPlGH.Statement.Signature.arity (hget i)).symm) y

omit P in
/-- **Base access from drawn data** (for Theorem 28.1). The
tied edges and the zero binary of a base palette are split into series
compositions of two zero-free tied edges (`Cycles.baseTied_split`). The
atoms, mirrors, eq3 and the zero-free factors are drawn by one pump atom
datum over a field `E` containing `F`: the atoms by their rimmed physical
atoms, the factors by single edges of their physical labels, whose
compressions read them on the cube colours. The palette of these readings,
with an identity binary on the right, has access; it realizes every base
tensor of the palette (the tied ones by the plane series gadget
`Cycles.realized_series`); and access descends along the embedding of `F`
in `E`. -/
theorem baseAccess_of_atomData {G : Type} (group : Fin e → G) (F : ExactFieldPresentation)
    {d : ℕ} (cube : Fin d ≃ Cube e) (he : 0 < e) (data : DrawnBaseData host group F pal cube) :
    Cycles.BaseAccess host group F pal cube := by
  intro pal' hleft hright
  let S := F.complexEmbedding.fieldRange
  have hf : ∀ i : Fin pal'.left.length, ∃ f : Cycles.Tensor e,
      Cycles.BaseTensor group S pal (pal'.left.get i).arity f ∧
      ∀ l : List (Cube e), l.length = (pal'.left.get i).arity →
        f l = Cycles.signatureTensor F.complexEmbedding cube (pal'.left.get i) l :=
    fun i => hleft _ (List.get_mem _ _)
  choose f hbase hval using hf
  -- the tied clauses as series compositions of zero-free tied edges
  have hsplit : ∀ j, ∃ u v : G → Bool → ℂ, (∀ g t, u g t ∈ S) ∧ (∀ g t, v g t ∈ S) ∧
      (∀ q, Cycles.tiedPrimal u q ≠ 0) ∧ (∀ q, Cycles.tiedPrimal v q ≠ 0) ∧
      (¬ AtomBaseTensor pal (pal'.left.get j).arity (f j) →
        (pal'.left.get j).arity = 2 ∧ ∀ x y, f j [x, y] =
          ((2 : ℂ) ^ e)⁻¹ * ∑ z : Cube e, Cycles.tiedEdge group u x z * Cycles.tiedEdge group v z y) := by
    intro j
    by_cases hA : AtomBaseTensor pal (pal'.left.get j).arity (f j)
    · obtain ⟨u, v, hu, hv, hpu, hpv, -⟩ :=
        Cycles.exists_tiedWeights_split S (fun _ _ => 0) (fun _ _ => S.zero_mem)
      exact ⟨u, v, hu, hv, hpu, hpv, fun h => absurd hA h⟩
    · have hT : (pal'.left.get j).arity = 2 ∧ (f j = (fun _ => 0) ∨ ∃ w : G → Bool → ℂ,
          (∀ g t, w g t ∈ S) ∧ f j = Cycles.ofBinary (Cycles.tiedEdge group w)) := by
        rcases hbase j with hb | hb | hb | hb | hb
        · exact absurd (Or.inl hb) hA
        · exact absurd (Or.inr (Or.inl hb)) hA
        · exact absurd (Or.inr (Or.inr hb)) hA
        · exact ⟨hb.1, Or.inl hb.2⟩
        · exact ⟨hb.1, Or.inr hb.2⟩
      obtain ⟨u, v, hu, hv, hpu, hpv, hrel⟩ := Cycles.baseTied_split group S he hT.2
      exact ⟨u, v, hu, hv, hpu, hpv, fun _ => ⟨hT.1, hrel⟩⟩
  choose u v hu hv hpu hpv hrel using hsplit
  -- the drawn family: each base tensor twice, or its two zero-free factors
  let entry : Fin pal'.left.length × Fin 2 → (_ : ℕ) × Cycles.Tensor e := fun js =>
    if AtomBaseTensor pal (pal'.left.get js.1).arity (f js.1) then
      ⟨(pal'.left.get js.1).arity, f js.1⟩
    else if js.2 = 0 then ⟨2, Cycles.ofBinary (Cycles.tiedEdge group (u js.1))⟩
    else ⟨2, Cycles.ofBinary (Cycles.tiedEdge group (v js.1))⟩
  have hentA : ∀ j s, AtomBaseTensor pal (pal'.left.get j).arity (f j) →
      entry (j, s) = ⟨(pal'.left.get j).arity, f j⟩ := by
    intro j s hA
    simp only [entry, hA, ↓reduceIte]
  have hent0 : ∀ j, ¬ AtomBaseTensor pal (pal'.left.get j).arity (f j) →
      entry (j, 0) = ⟨2, Cycles.ofBinary (Cycles.tiedEdge group (u j))⟩ := by
    intro j hA
    simp only [entry, hA, ↓reduceIte]
  have hent1 : ∀ j, ¬ AtomBaseTensor pal (pal'.left.get j).arity (f j) →
      entry (j, 1) = ⟨2, Cycles.ofBinary (Cycles.tiedEdge group (v j))⟩ := by
    intro j hA
    simp only [entry, hA, ↓reduceIte, one_ne_zero]
  have hcases : ∀ js, (AtomBaseTensor pal (pal'.left.get js.1).arity (f js.1) ∧
        entry js = ⟨(pal'.left.get js.1).arity, f js.1⟩) ∨
      (entry js = ⟨2, Cycles.ofBinary (Cycles.tiedEdge group (u js.1))⟩) ∨
      (entry js = ⟨2, Cycles.ofBinary (Cycles.tiedEdge group (v js.1))⟩) := by
    rintro ⟨j, s⟩
    by_cases hA : AtomBaseTensor pal (pal'.left.get j).arity (f j)
    · exact Or.inl ⟨hA, hentA j s hA⟩
    · fin_cases s
      · exact Or.inr (Or.inl (hent0 j hA))
      · exact Or.inr (Or.inr (hent1 j hA))
  have hentry : ∀ js, AtomBaseTensor pal (entry js).1 (entry js).2 ∨
      ZeroFreeTied group S (entry js).1 (entry js).2 := by
    intro js
    rcases hcases js with ⟨hA, he'⟩ | he' | he' <;> rw [he']
    · exact Or.inl hA
    · exact Or.inr ⟨rfl, u js.1, hu js.1, hpu js.1, rfl⟩
    · exact Or.inr ⟨rfl, v js.1, hv js.1, hpv js.1, rfl⟩
  let L : Fin (pal'.left.length * 2) → (_ : ℕ) × Cycles.Tensor e :=
    fun k => entry (finProdFinEquiv.symm k)
  obtain ⟨E, new, pal₁, P, hd, hnew, hcube, access, ⟨c₀, hc₀⟩, hdat⟩ :=
    data (pal'.left.length * 2) L (fun k => hentry _)
  subst hd
  have hcube' : ∀ y, P.cube y = cube y := fun y => (hcube y).symm
  -- the readings of the base tensors
  have hreadf : ∀ j (a : Fin (pal'.left.get j).arity → Fin P.d),
      F.complexEmbedding ((pal'.left.get j).table a) = f j (List.ofFn fun p => P.cube (a p)) := by
    intro j a
    have hlen : (List.ofFn fun p => P.cube (a p)).length = (pal'.left.get j).arity := List.length_ofFn
    rw [hval j _ hlen, Cycles.signatureTensor]
    simp only [hlen, ↓reduceDIte]
    congr 2
    funext p
    simp only [List.get_ofFn, hcube', Equiv.symm_apply_apply]
    rfl
  -- every drawn tensor takes values in the image of `E`
  let Good : (_ : ℕ) × Cycles.Tensor e → Prop := fun x =>
    ∀ y : Fin x.1 → Fin P.d, ∃ z : E.K, E.complexEmbedding z = x.2 (List.ofFn fun p => P.cube (y p))
  have hgood : ∀ js, Good (entry js) := by
    intro js
    rcases hcases js with ⟨_, he'⟩ | he' | he' <;> rw [he'] <;> intro y
    · exact ⟨new ((pal'.left.get js.1).table y), (hnew _).trans (hreadf js.1 y)⟩
    · obtain ⟨z, hz⟩ := Cycles.tiedEdge_mem group S (u js.1) (hu js.1) (P.cube (y 0)) (P.cube (y 1))
      exact ⟨new z, (hnew z).trans hz⟩
    · obtain ⟨z, hz⟩ := Cycles.tiedEdge_mem group S (v js.1) (hv js.1) (P.cube (y 0)) (P.cube (y 1))
      exact ⟨new z, (hnew z).trans hz⟩
  -- the palette of readings, with an identity binary on the right
  let palN : SymPlGH.Statement.Palette E.K P.d := pal'.map new.toRingHom
  let sigX : Fin (pal'.left.length * 2) → SymPlGH.Statement.Signature E.K P.d :=
    fun k => readSignature E P.cube (L k).1 (L k).2
  let palX : SymPlGH.Statement.Palette E.K P.d :=
    ⟨List.ofFn sigX, palN.right ++ [idBinary E.K P.d]⟩
  have hrightX : ∀ σ ∈ palX.right, ∃ h : σ.arity = 2,
      ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0 := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hσ
      obtain ⟨h2, ht⟩ := hright τ hτ
      refine ⟨h2, fun x => ?_⟩
      change new (τ.table x) = _
      rw [ht x]
      split_ifs with h1 h2 h2
      · simp
      · exact absurd h1 h2
      · exact absurd h2 h1
      · simp
    · rw [List.mem_singleton.mp hσ]
      exact ⟨rfl, fun x => rfl⟩
  have accX : SymPlGH.Hardness.Sorted.AtomPaletteAccess host (Cycles.exactPresentation E palX) := by
    refine atomPaletteAccess_of_entries P access c₀ hc₀ sigX _ (fun k => ?_) hrightX
    by_cases hA : AtomBaseTensor pal (L k).1 (L k).2
    · exact exists_entry_atom P (Classical.choice ((hdat k).1 hA)) (hgood _)
    · have hZ := (hentry (finProdFinEquiv.symm k)).resolve_left hA
      obtain ⟨pl, c, hc, hpl⟩ := (hdat k).2 hZ
      exact exists_entry_label P c₀ hZ.1 pl c hc hpl (hgood _)
  -- the drawn tensors are left signatures of the palette of readings
  have hleftHas : ∀ k, Cycles.LeftHas P.cube E.complexEmbedding palX (L k).1 (L k).2 := by
    intro k
    have hlen : (paletteSide palX false).length = pal'.left.length * 2 := List.length_ofFn
    have hget : (paletteSide palX false).get (Fin.cast hlen.symm k) = sigX k := List.get_ofFn sigX _
    have h₁ : ((paletteSide palX false).get (Fin.cast hlen.symm k)).arity = (L k).1 :=
      (congrArg SymPlGH.Statement.Signature.arity hget).trans rfl
    refine ⟨Fin.cast hlen.symm k, h₁, fun a => ?_⟩
    exact (congrArg E.complexEmbedding (signatureTable_cast_congr' _ (sigX k) hget h₁.symm rfl a)).trans
      (readSignature_read E P.cube _ _ (hgood _) _)
  have hk : ∀ js, L (finProdFinEquiv js) = entry js := fun js => by
    simp only [L, Equiv.symm_apply_apply]
  -- the identity binary on the right
  have hidlen : palN.right.length < (paletteSide palX true).length := by
    change palN.right.length < (palN.right ++ [idBinary E.K P.d]).length
    simp
  have hid : (paletteSide palX true).get ⟨palN.right.length, hidlen⟩ = idBinary E.K P.d := by
    change (palN.right ++ [idBinary E.K P.d]).get ⟨palN.right.length, _⟩ = _
    simp
  have hidar : ((paletteSide palX true).get ⟨palN.right.length, hidlen⟩).arity = 2 :=
    (congrArg SymPlGH.Statement.Signature.arity hid).trans rfl
  let I : Cycles.IdentityRight palX :=
    { index := ⟨palN.right.length, hidlen⟩
      arity := hidar
      table := fun a =>
        (signatureTable_cast_congr' _ (idBinary E.K P.d) hid hidar.symm rfl a).trans rfl }
  have : CharZero E.K := E.charZero
  -- every left signature of the moved palette is realized
  have hreal : ∀ σ ∈ palN.left, ∃ g : Cycles.Tensor e,
      Cycles.Realized P.cube E.complexEmbedding palX σ.arity g ∧
        ∀ a, E.complexEmbedding (σ.table a) = Cycles.toB P.cube σ.arity g a := by
    intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hσ
    obtain ⟨j, rfl⟩ := List.get_of_mem hτ
    refine ⟨f j, ?_, fun a => ?_⟩
    · by_cases hA : AtomBaseTensor pal (pal'.left.get j).arity (f j)
      · have h0 := hleftHas (finProdFinEquiv (j, 0))
        rw [hk, hentA j 0 hA] at h0
        exact Cycles.Realized.of_leftHas h0
      · obtain ⟨h2, hrelj⟩ := hrel j hA
        have hU := hleftHas (finProdFinEquiv (j, 0))
        rw [hk, hent0 j hA] at hU
        have hV := hleftHas (finProdFinEquiv (j, 1))
        rw [hk, hent1 j hA] at hV
        have hS := (Cycles.realized_series I (Cycles.Realized.of_leftHas hU)
          (Cycles.Realized.of_leftHas hV)).smul (((2 : E.K) ^ e)⁻¹)
            (inv_ne_zero (pow_ne_zero _ two_ne_zero))
        refine (hS.cast h2.symm).congr fun l hl => ?_
        have hl2 : l.length = 2 := hl.trans h2
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
        · simp at hl2
        · simp at hl2
        · rw [hrelj a b]
          simp only [map_inv₀, map_pow, map_ofNat, Cycles.ofBinary, List.getD_cons_zero,
            List.getD_cons_succ]
          refine congrArg (HMul.hMul (2 ^ e)⁻¹) ?_
          rw [Cycles.tiedEdge_series, Cycles.tiedEdge_series, Cycles.tiedEdge_symm]
        · simp at hl2
    · exact (hnew _).trans (hreadf j a)
  have accExt := Cycles.atomPaletteAccess_extend_realized host (Cycles.exactPresentation E palX)
    E.complexEmbedding P.cube palN.left hreal accX
  have accN : SymPlGH.Hardness.Sorted.AtomPaletteAccess host (Cycles.exactPresentation E palN) := by
    obtain ⟨A⟩ := accExt
    have hl : ∀ σ ∈ palN.left, σ ∈ (palX.extend palN.left []).left :=
      fun σ hσ => List.mem_append_right _ hσ
    have hr : ∀ σ ∈ palN.right, σ ∈ (palX.extend palN.left []).right :=
      fun σ hσ => List.mem_append_left _ (List.mem_append_left _ hσ)
    exact ⟨A.comp (paletteRelabelQuery (Cycles.exactPresentation E palN) (palX.extend palN.left [])
      (PaletteLabelTable.ofInclusion _ _ hl hr))⟩
  exact atomPaletteAccess_of_fieldDescent host (Cycles.exactPresentation F pal')
    (Cycles.exactPresentation E palN) new rfl accN

end SymPlGH.Hardness.Sorted.Pump
