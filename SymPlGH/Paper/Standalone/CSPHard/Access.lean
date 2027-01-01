module

public import SymPlGH.Paper.Standalone.CSPHard.Statement
public import SymPlGH.Hardness.Ordinary.MomentAtomAccess
public import SymPlGH.Hardness.Ordinary.MomentFormClosed
public import SymPlGH.Hardness.Sorted.HolantInterpolation

/-!
# Access to a target plane Holant problem

Theorem 27.1 and Lemmas 21.2 and 21.5, for reductions
to the plane Holant problem of an arbitrary target palette `T` in place of a
Pl-GH host. Each step is a costed finite query between plane Holant problems
composed with the given access to `T`:

* realized members and sub-palettes (`holantAccess_extend_realized`,
  `holantAccess_of_subPalette`), field embeddings and descent;
* product interpolation (`holantAccess_interpolate`), the tied tables from
  the prime tied table (`holantAccess_appendTied_of_prime_holant`) and a
  zero-free point of the all-ones component of a mixed frame
  (`holantAccess_appendPoint_holant`);
* the tied-free binaries of the frame over atoms
  (`holantAccess_of_frameActual`) and base access from atom access when the
  tied-free frame is a tied binary frame (`baseAccessTo_of_atoms`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Standalone.CSPHard

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Hardness.Ordinary.Channel SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Bridge.PaletteFormalBoundary SymPlGH.Reduction.Exact
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.MixedTriangles
open PlanarHom.Complexity.MixedCode PlanarHom.ProductCompatibility
open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped Classical Matrix ComplexConjugate

variable {e d : ℕ}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- **Product interpolation to a target** (Lemma 21.2 at the Holant level). Let
a palette over an exact field have the ternary equality on the left, the
identity on the right and a binary left label `B`, and let `N` be a binary
table vanishing where `B` does, whose entries on products of every length
are a function of those of `B`. Then access of the palette to `T` gives
access of the palette with `N` added on the left. -/
theorem holantAccess_interpolate {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (F : ExactFieldPresentation) (pal : SymPlGH.Statement.Palette F.K d) (B N : Fin d → Fin d → F.K)
    (hB : binaryOfColours B ∈ pal.left) (eq : HasEqualityLeft pal) (id : HasIdentityRight pal)
    (zero : ∀ x y, B x y = 0 → N x y = 0)
    (products : HasProductMaps (fun p : Fin d × Fin d => B p.1 p.2) (fun p => N p.1 p.2))
    (access : HolantAccess T (exactPresentation F pal)) :
    HolantAccess T (exactPresentation F (pal.extend [binaryOfColours N] [])) := by
  obtain ⟨L⟩ := HolantLadder.nonempty_ladderData pal B hB eq id
  obtain ⟨query⟩ := access
  exact ⟨query.comp (HolantLadder.interpolationQuery (exactPresentation F pal) B N L zero products)⟩


/-- **Access for realized members.** If the target has access for a palette
with the identity binary on the right, it has access for the palette
extended on the left by signatures that are, through an injective
embedding, realized tensors. -/
theorem holantAccess_extend_realized {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (Q : Presentation d) (emb : Q.K →+* ℂ) (cube : Fin d ≃ Cube e)
    (newLeft : List (Statement.Signature Q.K d))
    (hreal : ∀ σ ∈ newLeft, ∃ f : Cycles.Tensor e, Realized cube emb Q.palette σ.arity f ∧
      ∀ a, emb (σ.table a) = toB cube σ.arity f a)
    (access : HolantAccess T Q) : HolantAccess T (Q.extend newLeft []) := by
  classical
  have hdata : ∀ j : Fin newLeft.length, ∃ c : Q.K, c ≠ 0 ∧
      ∃ D : PaletteFormalBoundary Q.palette (fun _ : Fin (newLeft.get j).arity => true),
        ∀ ports, D.sourceValue ports = c * (newLeft.get j).table ports := by
    intro j
    obtain ⟨f, ⟨c, hc, v, hv, hval⟩, htab⟩ := hreal (newLeft.get j) (List.get_mem _ _)
    obtain ⟨D, rfl⟩ : v ∈ Set.range (sourceValue (first := Q.palette)
        (colour := fun _ : Fin (newLeft.get j).arity => true)) := by
      rw [range_sourceValue]; exact hv
    refine ⟨c, hc, D, fun ports => emb.injective ?_⟩
    rw [hval, map_mul, htab]
  choose scalar hscalar actual htable using hdata
  obtain ⟨A⟩ := access
  exact ⟨A.comp (leftMemberStructuredFiniteQuery Q newLeft
    (leftMemberSubstitution Q newLeft actual scalar hscalar htable))⟩

/-- **Access of a sub-palette.** If every left signature of `sub` is a left
signature of `pal` and every right signature of `sub` a right signature of
`pal`, access of `pal` gives access of `sub`. -/
theorem holantAccess_of_subPalette {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (F : PlanarCounting.Statement.ExactFieldPresentation) (pal sub : Palette F.K d)
    (hl : ∀ σ ∈ sub.left, σ ∈ pal.left) (hr : ∀ σ ∈ sub.right, σ ∈ pal.right)
    (access : HolantAccess T (exactPresentation F pal)) :
    HolantAccess T (exactPresentation F sub) := by
  obtain ⟨query⟩ := access
  let S := exactPresentation F sub
  let pal' : Palette S.K d := pal
  let table : PaletteLabelTable S.palette pal' := subPaletteTable sub pal hl hr
  let step : ProgramRecovery (planeInputBitEncoding S) (planeInputBitEncoding (S.withPalette pal'))
      (valueBitEncoding S) (valueBitEncoding S) (planarHolantTarget S)
      (planarHolantTarget (S.withPalette pal')) :=
    { transformProgram := paletteLabelOfficialProgram S pal' table
      recoverProgram := projectSecond (planeInputBitEncoding S) (valueBitEncoding S)
      correct := fun input => by
        rw [projectSecond_run]
        exact table.mapPlaneInput_value S pal' input }
  exact ⟨query.comp (step.toStructuredFiniteQuery 0)⟩


/-- **Access through a field embedding.** -/
theorem holantAccess_of_fieldEmbedding {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (P Q : Presentation d) (embedding : P.K →ₐ[ℚ] Q.K)
    (hpalette : Q.palette = P.palette.map embedding.toRingHom)
    (access : HolantAccess T P) :
    HolantAccess T Q := by
  obtain ⟨query⟩ := access
  let lift : PlaneInput Q → PlaneInput P := (fieldEmbeddingPlaneInputEquiv P Q
    embedding hpalette).symm
  let prog : Program (PlaneInput Q) (PlaneInput P) (planeInputBitEncoding Q)
    (planeInputBitEncoding P) :=
    { run := lift
      outputSize := PolynomialOutputSize.transport_encoding
        (rawInputEncoding := planeInputBitEncoding Q)
        (rawOutputEncoding := planeInputBitEncoding Q) (rawFunction := id) id lift
        (fun _ => rfl) (fun _ => rfl) (polynomialOutputSize_id (planeInputBitEncoding Q))
      polytime := PolytimeComputable.transport_encoding
        (rawInputEncoding := planeInputBitEncoding Q)
        (rawOutputEncoding := planeInputBitEncoding Q) (rawFunction := id) id lift
        (fun _ => rfl) (fun _ => rfl) (identity_polytime (planeInputBitEncoding Q)) }
  let pars : ProgramParsimonious (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (fun input => planarHolantTarget P (lift input)) (planarHolantTarget P) :=
    { transformProgram := prog
      correct := fun _ => rfl }
  have inner := (query.comp ((ProgramRecovery.ofParsimonious (valueBitEncoding P)
    pars).toStructuredFiniteQuery
    0)).postprocessSource (SymPlGH.Hardness.Ordinary.fieldEmbeddingValueProgram P Q embedding)
  have target : (fun input : PlaneInput Q =>
      (SymPlGH.Hardness.Ordinary.fieldEmbeddingValueProgram P Q embedding).run
        (planarHolantTarget P (lift input))) =
      planarHolantTarget Q := by
    funext input
    exact (holant_fieldEmbedding P Q embedding hpalette input.val).symm
  rw [target] at inner
  exact ⟨inner⟩


/-- **Access descends along a field embedding.** -/
theorem holantAccess_of_fieldDescent {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (P Q : Presentation d) (embedding : P.K →ₐ[ℚ] Q.K)
    (hpalette : Q.palette = P.palette.map embedding.toRingHom)
    (access : HolantAccess T Q) :
    HolantAccess T P := by
  obtain ⟨query⟩ := access
  obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective embedding.toLinearMap
    (LinearMap.ker_eq_bot.mpr embedding.injective)
  let push : PlaneInput P → PlaneInput Q := fieldEmbeddingPlaneInputEquiv P Q embedding hpalette
  let prog : Program (PlaneInput P) (PlaneInput Q) (planeInputBitEncoding P)
    (planeInputBitEncoding Q) :=
    { run := push
      outputSize := PolynomialOutputSize.transport_encoding
        (rawInputEncoding := planeInputBitEncoding P)
        (rawOutputEncoding := planeInputBitEncoding P) (rawFunction := id) id push
        (fun _ => rfl) (fun _ => rfl) (polynomialOutputSize_id (planeInputBitEncoding P))
      polytime := PolytimeComputable.transport_encoding
        (rawInputEncoding := planeInputBitEncoding P)
        (rawOutputEncoding := planeInputBitEncoding P) (rawFunction := id) id push
        (fun _ => rfl) (fun _ => rfl) (identity_polytime (planeInputBitEncoding P)) }
  let pars : ProgramParsimonious (planeInputBitEncoding P) (planeInputBitEncoding Q)
      (fun input => planarHolantTarget Q (push input)) (planarHolantTarget Q) :=
    { transformProgram := prog
      correct := fun _ => rfl }
  have inner := (query.comp ((ProgramRecovery.ofParsimonious (valueBitEncoding Q)
    pars).toStructuredFiniteQuery
    0)).postprocessSource (SymPlGH.Hardness.Ordinary.linearValueProgram Q P ret)
  have target : (fun input : PlaneInput P =>
      (SymPlGH.Hardness.Ordinary.linearValueProgram Q P ret).run
        (planarHolantTarget Q (push input))) =
      planarHolantTarget P := by
    funext input
    change ret (holant Q.palette input.val) = holant P.palette input.val
    rw [holant_fieldEmbedding P Q embedding hpalette]
    exact LinearMap.congr_fun hret _
  rw [target] at inner
  exact ⟨inner⟩


/-- **A finite family of product-interpolated tables.** Iterating
`holantAccess_interpolate` pays any finite family of tables, each vanishing
where a binary left label `B j` of the palette does and with product maps from
it. -/
theorem holantAccess_appendFamily_of_interpolation
    {d' a : ℕ} (T : SymPlGH.Statement.Presentation d') (F : ExactFieldPresentation)
    (pal : SymPlGH.Statement.Palette F.K d) (B N : Fin a → Fin d → Fin d → F.K)
    (hB : ∀ j, binaryOfColours (B j) ∈ pal.left) (eq : HasEqualityLeft pal)
    (id : HasIdentityRight pal)
    (zero : ∀ j x y, B j x y = 0 → N j x y = 0)
    (products : ∀ j, HasProductMaps (fun p : Fin d × Fin d => B j p.1 p.2) (fun p => N j p.1 p.2))
    (access : HolantAccess T (exactPresentation F pal)) :
    HolantAccess T
      (exactPresentation F (pal.extend (List.ofFn fun j => binaryOfColours (N j)) [])) := by
  induction a with
  | zero =>
    have same : pal.extend (List.ofFn fun j : Fin 0 => binaryOfColours (N j)) [] = pal := by
      simp [SymPlGH.Statement.Palette.extend]
    rw [same]
    exact access
  | succ a ih =>
    have prev := ih (fun j => B j.castSucc) (fun j => N j.castSucc) (fun j => hB j.castSucc)
      (fun j => zero j.castSucc) (fun j => products j.castSucc)
    let L := List.ofFn fun j : Fin a => binaryOfColours (N j.castSucc)
    have next := holantAccess_interpolate T F (pal.extend L []) (B (Fin.last a)) (N (Fin.last a))
      (List.mem_append_left _ (hB (Fin.last a)))
      (eq.extend L []) (id.extend L []) (zero (Fin.last a)) (products (Fin.last a)) prev
    rw [extend_extend_left] at next
    have list : List.ofFn (fun j : Fin (a + 1) => binaryOfColours (N j)) =
        L ++ [binaryOfColours (N (Fin.last a))] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    rw [list]
    exact next

/-- **Tied tables from the prime tied table, at the Holant level**
(Theorem 27.1 and Lemma 21.2). If the prime tied table of a frame group is a left
label of a palette with the ternary equality on the left and the identity
on the right, and the palette has access, then so has the palette extended
by any finite family of tied tables, projections and the zero binary
included. -/
theorem holantAccess_appendTied_of_prime_holant
    {d' e d a : ℕ} {G : Type} [Fintype G]
    (T : SymPlGH.Statement.Presentation d') (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (pal : SymPlGH.Statement.Palette F.K d)
    (idRight : HasIdentityRight pal) (eqLeft : HasEqualityLeft pal)
    (group : Fin e → G) (prime : G × Bool → ℕ) (hprime : ∀ j, (prime j).Prime)
    (separate : Function.Injective prime)
    (hprimeSig : binSig F cube (Matrix.of fun x y =>
      tiedBinaryWeight group (fun j => (prime j : F.K)) x y)
      ∈ pal.left)
    (access : HolantAccess T (exactPresentation F pal))
    (weight : Fin a → G × Bool → F.K) :
    HolantAccess T (exactPresentation F (pal.extend
      (List.ofFn fun j => binSig F cube (Matrix.of fun x y => tiedBinaryWeight group (weight j)
        x y)) [])) := by
  let _ : CharZero F.K := F.charZero
  let B : Fin d → Fin d → F.K := fun x y => tiedBinaryWeight group (fun j => (prime j : F.K))
    (cube x) (cube y)
  let N (j : Fin a) : Fin d → Fin d → F.K := fun x y => tiedBinaryWeight group (weight j)
    (cube x) (cube y)
  have nonzero (x y : Fin d) : B x y ≠ 0 := by
    simp only [B, tiedBinaryWeight]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hprime _).ne_zero
  have products (j : Fin a) :
      HasProductMaps (fun p : Fin d × Fin d => B p.1 p.2) (fun p => N j p.1 p.2) :=
    hasProductMaps_of_read _ _ _ _ (fun p : Fin d × Fin d => (cube p.1, cube p.2))
      (tiedBinaryWeight_hasProductMaps group prime hprime separate (weight j))
      (fun _ _ => rfl) (fun _ _ => rfl)
  exact holantAccess_appendFamily_of_interpolation T F pal (fun _ => B) N
    (fun _ => hprimeSig) eqLeft idRight
    (fun j x y hz => absurd hz (nonzero x y)) products access

/-- Realized graph values of a palette are added by fixed substitution. -/
theorem holantAccess_extend_graphValues
    {d' e b a : ℕ} (T : SymPlGH.Statement.Presentation d') (F : ExactFieldPresentation)
    (cube : Fin d ≃ Cube e) (pal : SymPlGH.Statement.Palette F.K d)
    (idRight : HasIdentityRight pal) (eqLeft : HasEqualityLeft pal)
    (Ms : Fin b → CubeMatrix e F.K) (hMs : ∀ l, binSig F cube (Ms l) ∈ pal.left)
    (B : Fin a → CubeMatrix e F.K) (placed : ∀ i, PlacedBinaryValue {X | ∃ l, Ms l = X} ∅ (B i))
    (access : HolantAccess T (exactPresentation F pal)) :
    HolantAccess T (exactPresentation F (pal.extend
      (List.ofFn fun i => binSig F cube (B i)) [])) := by
  have h := holantAccess_extend_realized T (exactPresentation F pal) F.complexEmbedding cube
    (List.ofFn fun i => binSig F cube (B i)) (fun σ hσ => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hσ
      refine ⟨ofBinary ((B i).map F.complexEmbedding),
        SymPlGH.Hardness.Ordinary.Moments.openGraphWriter cube F.complexEmbedding pal Ms
          (fun l => binSig_leftHas F cube (hMs l))
          (eqLeft.left_has cube F.complexEmbedding) idRight.nonempty.some (placed i), fun x => ?_⟩
      simp [binSig, toB, ofBinary, Matrix.map_apply, List.ofFn_succ]; rfl) access
  exact h

/-- **A zero-free component point is paid, at the Holant level**
(Theorem 27.1 and Lemma 21.2). -/
theorem holantAccess_appendPoint_holant
    {d' e b : ℕ} (T : SymPlGH.Statement.Presentation d')
    (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e) (pal : SymPlGH.Statement.Palette F.K d)
    (idRight : HasIdentityRight pal) (eqLeft : HasEqualityLeft pal)
    (Ms : Fin b → CubeMatrix e F.K) (hMs : ∀ l, binSig F cube (Ms l) ∈ pal.left)
    (A : CubeMatrix e F.K)
    (member : A ∈ matrixAllOnesComponent
      (mixedFrame {X | ∃ l, (fun _ : Fin b => (0 : ℤ)) l = 0 ∧ Ms l = X}
        (Set.range (Code.cycleTable Ms (Fin.elim0 : Fin 0 → Fin 3 → Fin b))))
      (mixedFrame_ones _ _))
    (zeroFree : ∀ x y, A x y ≠ 0)
    (access : HolantAccess T (exactPresentation F pal)) :
    HolantAccess T
      (exactPresentation F (pal.extend [binSig F cube A] [])) := by
  let _ : CharZero F.K := F.charZero
  let _ : NumberField F.K := F.numberField
  let Nset : Set (CubeMatrix e F.K) := {X | ∃ l, (fun _ : Fin b => (0 : ℤ)) l = 0 ∧ Ms l = X}
  let Tc := Set.range (Code.cycleTable Ms (Fin.elim0 : Fin 0 → Fin 3 → Fin b))
  let W := mixedFrame Nset Tc
  let actual := {B | PlacedBinaryValue Nset Tc B}
  let _ : TopologicalSpace (CubeMatrix e F.K) := matrixFrameTopology (Cube e) F.K
  obtain ⟨a, roster, belongs, tests⟩ := exists_allOnesComponent_unitRoster W actual
    (mixedFrame_ones Nset Tc) isClosed_closure (fun _ x _ y => mixedFrame_hadamard Nset Tc x y)
    (fun _ live => subset_closure live) subset_rfl
  let B (i : Fin a) : CubeMatrix e F.K := fun x y => roster i (x, y)
  have placed (i : Fin a) : PlacedBinaryValue {X | ∃ l, Ms l = X} ∅ (B i) := by
    obtain ⟨Tm, ht, entries⟩ := belongs i
    have same : Tm = B i := matrixCoordinates_injective entries
    have hp : PlacedBinaryValue Nset Tc (B i) := same ▸ ht.2
    refine placedBinaryValue_mono (by rintro X ⟨l, -, hl⟩; exact ⟨l, hl⟩) ?_ hp
    rintro _ ⟨j, _⟩
    exact j.elim0
  -- the roster as left labels over the exact field
  let pal₁ := pal.extend (List.ofFn fun i => binSig F cube (B i)) []
  have access₁ : HolantAccess T (exactPresentation F pal₁) :=
    holantAccess_extend_graphValues T F cube pal idRight eqLeft Ms hMs B placed access
  -- the torus factorization of the target
  let target (p : Cube e × Cube e) : F.Kˣ := Units.mk0 (A p.1 p.2) (zeroFree p.1 p.2)
  have criterion := tests target ⟨A, member, rfl⟩
  let lift := Units.map F.intoQbar.toMonoidHom
  have inj : Function.Injective lift := Units.map_injective F.intoQbar.injective
  have respects (ex : Cube e × Cube e → ℤ)
      (hx : ∀ l, torusCharacter ex (fun i => lift (roster l i)) = 1) :
      torusCharacter ex (fun i => lift (target i)) = 1 := by
    rw [torusCharacter_map, criterion ex, map_one]
    intro l
    have exactRel := hx l
    rw [torusCharacter_map, ← map_one lift] at exactRel
    rw [inj exactRel]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow _⟩
  obtain ⟨factors, product⟩ :=
    exists_torusCharacterFactors_of_algebraicClosure (fun l i => lift (roster l i))
      (fun i => lift (target i)) respects
  let ψ (l : Fin a) := zeroExtendedUnitCharacter (factors l)
  let value (l : Fin a) (x y : Cube e) := ψ l (F.intoQbar (B l x y))
  let constants := Finset.univ.image (fun t : Fin a × Cube e × Cube e => value t.1 t.2.1 t.2.2)
  let E := F.extendFiniteQbarConstants constants
  let embed : F.K →ₐ[ℚ] E.K := F.intoExtendedQbarField constants
  let N (l : Fin a) : CubeMatrix e E.K := fun x y =>
    ⟨value l x y, F.constant_mem_extendedQbarField constants _ (Finset.mem_image.mpr
      ⟨(l, x, y), Finset.mem_univ _, rfl⟩)⟩
  have resultRead (x y : Cube e) : ∏ l, N l x y = embed (A x y) := by
    apply E.intoQbar.injective
    rw [map_prod]
    have exactProduct := congrArg (Units.coeHom (AlgebraicClosure ℚ)) (product (x, y))
    rw [map_prod] at exactProduct
    change F.intoQbar (A x y) = ∏ l, (factors l (lift (roster l (x, y))) : AlgebraicClosure
      ℚ) at exactProduct
    change (∏ l, ψ l (F.intoQbar (B l x y))) = F.intoQbar (A x y)
    rw [exactProduct]
    apply Finset.prod_congr rfl
    intro l _
    exact zeroExtendedUnitCharacter_unit (factors l) (lift (roster l (x, y)))
  -- lift to the extension field
  let palE := pal₁.map embed.toRingHom
  have accessE : HolantAccess T (exactPresentation E palE) :=
    holantAccess_of_fieldEmbedding T (exactPresentation F pal₁)
      (exactPresentation E palE) embed rfl access₁
  have idE : HasIdentityRight palE := (idRight.extend _ []).map embed.toRingHom
  have eqE : HasEqualityLeft palE := (eqLeft.extend _ []).map embed.toRingHom
  let Bc (l : Fin a) : Fin d → Fin d → E.K := fun x y => embed (B l (cube x) (cube y))
  let Nc (l : Fin a) : Fin d → Fin d → E.K := fun x y => N l (cube x) (cube y)
  have hB (l : Fin a) : binaryOfColours (Bc l) ∈ palE.left :=
    List.mem_map.mpr ⟨binSig F cube (B l), List.mem_append_right _
      (binSig_mem_ofFn F cube B l), rfl⟩
  have products (l : Fin a) :
      HasProductMaps (fun p : Fin d × Fin d => Bc l p.1 p.2) (fun p => Nc l p.1 p.2) :=
    hasProductMaps_of_embedded_monoidWithZeroHom E.intoQbar _ _ (ψ l) (fun _ => rfl)
  have zero (l : Fin a) (x y : Fin d) (hz : Bc l x y = 0) : Nc l x y = 0 := by
    apply E.intoQbar.injective
    change ψ l (F.intoQbar (B l (cube x) (cube y))) = E.intoQbar 0
    have vanishes : B l (cube x) (cube y) = 0 := embed.injective (hz.trans (map_zero embed).symm)
    rw [vanishes, map_zero, map_zero, map_zero]
  let palN := palE.extend (List.ofFn fun l => binaryOfColours (Nc l)) []
  have accessN : HolantAccess T (exactPresentation E palN) :=
    holantAccess_appendFamily_of_interpolation T E palE Bc Nc hB eqE idE zero products
      accessE
  -- the Hadamard product of the interpolated tables
  have hN (l : Fin a) : binSig E cube (N l) ∈ palN.left :=
    List.mem_append_right _ (List.mem_ofFn.mpr ⟨l, rfl⟩)
  let H : CubeMatrix e E.K := fun x y => ∏ l, N l x y
  have placedH : PlacedBinaryValue {X | ∃ l, N l = X} ∅ H := placedBinaryValue_prod N ∅
  let AE : CubeMatrix e E.K := A.map embed
  have accessA := holantAccess_extend_graphValues T E cube palN
    (idE.extend _ []) (eqE.extend _ []) N hN (fun _ : Fin 1 => H) (fun _ => placedH) accessN
  have readH : H = AE := by
    funext x y
    exact resultRead x y
  -- restrict to the image of the target palette and descend
  let sub := (pal.extend [binSig F cube A] []).map embed.toRingHom
  have accessSub : HolantAccess T (exactPresentation E sub) := by
    refine holantAccess_of_subPalette T E _ sub (fun σ hσ => ?_) (fun σ hσ => ?_) accessA
    · simp only [sub, SymPlGH.Statement.Palette.map, SymPlGH.Statement.Palette.extend,
        List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hσ
      rcases hσ with hσ | rfl
      · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hσ
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (List.mem_append_left _ hτ)))
      · refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨0, ?_⟩)
        rw [readH]
        rfl
    · simp only [sub, SymPlGH.Statement.Palette.map, SymPlGH.Statement.Palette.extend,
        List.map_append, List.append_nil] at hσ ⊢
      simpa [palN, palE, pal₁, SymPlGH.Statement.Palette.map,
        SymPlGH.Statement.Palette.extend] using
        List.mem_map.mp hσ
  exact holantAccess_of_fieldDescent T
    (exactPresentation F (pal.extend [binSig F cube A] [])) (exactPresentation E sub)
      embed rfl accessSub

/-- **Atoms and tied-free binaries.** With atom access, a palette whose left
signatures are atom readings or finitely many tied-free binaries of the frame
(`frameActual`), with identity binaries on the right, has access: every
tied-free binary is realized over atoms, mirrors, `eq3` and the zero binary
(`GenPal.realized_atoms`), and realized signatures are added by
`holantAccess_extend_realized`. -/
theorem holantAccess_of_frameActual {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e)
    (access : AtomAccessTo T F pal cube)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    {b : ℕ} (Ms : Fin b → CubeMatrix e F.K) (hMs : ∀ l, Ms l ∈ PumpOne.frameActual F pal)
    (pal' : SymPlGH.Statement.Palette F.K d)
    (hleft : ∀ σ ∈ pal'.left, (∃ f : Cycles.Tensor e, AtomTensor pal σ.arity f ∧
      ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor F.complexEmbedding cube σ l) ∨
        ∃ l, σ = cubeSig F cube (Ms l))
    (hright : ∀ σ ∈ pal'.right, ∃ h : σ.arity = 2,
      ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0) :
    HolantAccess T (exactPresentation F pal') := by
  let ι := F.complexEmbedding
  choose f hf hfM using fun l => binCoord_mem_repSet (hMs l)
  have hS' : ∀ z ∈ coeffField F, z ∈ Set.range ι := fun z hz => RingHom.mem_fieldRange.mp hz
  choose Ls hLs hRe using fun l =>
    GenPal.realized_atoms (emb := ι) (cube := cube) (F := F.K) hS' (hf l)
  let base : List ((_ : ℕ) × Cycles.Tensor e) := (List.ofFn Ls).flatten
  have hbase : ∀ x ∈ base, AtomTensor pal x.1 x.2 := by
    intro x hx
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hL
    exact hLs l x hxL
  let IsAtomSig : SymPlGH.Statement.Signature F.K d → Prop := fun σ => ∃ f : Cycles.Tensor e,
    AtomTensor pal σ.arity f ∧
    ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor ι cube σ l
  let atomSigs := pal'.left.filter fun σ => decide (IsAtomSig σ)
  have eqMem : ∀ l : List (Cube e), l.length = 3 → eq3 l ∈ coeffField F := fun l hl =>
    atomTensor_mem hS hpal (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) l hl
  let eqSig := PumpOne.sigOf F cube 3 eq3
  let Q : SymPlGH.Statement.Palette F.K d :=
    ⟨base.map (fun x => PumpOne.sigOf F cube x.1 x.2) ++ [eqSig] ++ atomSigs,
      [idSig F.K d] ++ pal'.right⟩
  have accQ : HolantAccess T (exactPresentation F Q) := by
    refine access Q (fun σ hσ => ?_) (fun σ hσ => ?_)
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rcases List.mem_append.mp hσ with hσ | hσ
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hσ
          exact ⟨x.2, hbase x hx, fun l hl =>
            PumpOne.signatureTensor_sigOf F cube x.1 x.2 (atomTensor_mem hS hpal (hbase x hx)) l hl⟩
        · rw [List.mem_singleton.mp hσ]
          exact ⟨eq3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun l hl =>
            PumpOne.signatureTensor_sigOf F cube 3 eq3 eqMem l hl⟩
      · exact of_decide_eq_true (List.mem_filter.mp hσ).2
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rw [List.mem_singleton.mp hσ]; exact idSig_right
      · exact hright σ hσ
  have idR : IdentityRight Q := ⟨⟨0, by simp [paletteSide, Q]⟩, rfl, fun a => rfl⟩
  have realized : ∀ l, Realized cube ι Q 2 (f l) := by
    intro l
    refine hRe l Q idR fun x hx => ?_
    have hxb : x ∈ base := List.mem_flatten.mpr ⟨Ls l, List.mem_ofFn.mpr ⟨l, rfl⟩, hx⟩
    exact PumpOne.leftHas_of_mem cube ι Q (σ := PumpOne.sigOf F cube x.1 x.2)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hxb, rfl⟩)))
      (fun a => PumpOne.sigOf_table F cube x.1 x.2 (atomTensor_mem hS hpal (hbase x hxb)) a)
  let mSig : Fin b → SymPlGH.Statement.Signature F.K d := fun l => cubeSig F cube (Ms l)
  have acc2 := holantAccess_extend_realized T (exactPresentation F Q) ι cube
    (List.ofFn mSig) (fun σ hσ => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hσ
      refine ⟨f l, realized l, fun a => ?_⟩
      simp only [mSig, toB, List.ofFn_succ, List.ofFn_zero]
      exact (hfM l _ _).symm) accQ
  refine holantAccess_of_subPalette T F (Q.extend (List.ofFn mSig) []) pal' (fun σ hσ => ?_)
    (fun σ hσ => ?_) acc2
  · rcases hleft σ hσ with hA | ⟨l, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_filter.mpr ⟨hσ, decide_eq_true hA⟩))
    · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨l, rfl⟩)
  · exact List.mem_append_left _ (List.mem_append_right _ hσ)

/-- **Base access from atom access** (Lemma 27.12) at the group of a tied binary
frame of the tied-free frame: the prime tied table of the group is a
zero-free point of the all-ones component of the tied-free frame
(`classTied_mem_component`), paid by `holantAccess_appendPoint_holant`; every
tied table with weights in the field, the zero binary included, is paid by
`holantAccess_appendTied_of_prime_holant`. -/
theorem baseAccessTo_of_atoms {d' : ℕ}
    (T : SymPlGH.Statement.Presentation d') (he : 0 < e) (F : ExactFieldPresentation)
    (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e) (access : AtomAccessTo T F pal cube)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    {m : ℕ} (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K)
    (hframe : frame.matrices = frameZero F pal) :
    BaseAccessTo T grp F pal cube := by
  intro pal' hleft hright
  have hl : ∀ j : Fin pal'.left.length, ∃ f : Cycles.Tensor e,
      BaseTensor grp (coeffField F) pal (pal'.left.get j).arity f ∧
        ∀ l : List (Cube e), l.length = (pal'.left.get j).arity →
          f l = signatureTensor F.complexEmbedding cube (pal'.left.get j) l :=
    fun j => hleft _ (List.get_mem _ _)
  choose f hfB hfv using hl
  obtain ⟨b, Ms, hMs, hsub⟩ := PumpOne.exists_mixed_allOnes F pal
  obtain ⟨prime, hprime, separate⟩ := exists_tiedGridPrimes (Fin m)
  let A : CubeMatrix e F.K := Matrix.of fun x y =>
    tiedBinaryWeight grp (fun j => (prime j : F.K)) x y
  have live (x y : Cube e) : A x y ≠ 0 := by
    simp only [A, Matrix.of_apply, tiedBinaryWeight]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (hprime _).ne_zero)
  have hA0 : A ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones := by
    have := classTied_mem_component F pal grp frame hframe (frameZero F pal) frameZero_ones
      (fun _ a _ b => frameZero_hadamard a b) le_rfl 1 (fun j => (prime j : F.K))
    have eq : (fun x y => 1 * tiedBinaryWeight grp (fun j => (prime j : F.K)) x y) = A := by
      funext x y
      simp [A]
    rwa [eq] at this
  have eqMem : ∀ l : List (Cube e), l.length = 3 → eq3 l ∈ coeffField F := fun l hl =>
    atomTensor_mem hS hpal (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) l hl
  let eqSig := PumpOne.sigOf F cube 3 eq3
  let IsAtomSig : SymPlGH.Statement.Signature F.K d → Prop := fun σ => ∃ f : Cycles.Tensor e,
    AtomTensor pal σ.arity f ∧
      ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor F.complexEmbedding cube σ l
  let atomSigs := pal'.left.filter fun σ => decide (IsAtomSig σ)
  let Q : SymPlGH.Statement.Palette F.K d :=
    ⟨List.ofFn (fun l => cubeSig F cube (Ms l)) ++ [eqSig] ++ atomSigs, [idSig F.K d] ++ pal'.right⟩
  have idR : ∃ σ ∈ Q.right, ∃ hσ : σ.arity = 2, ∀ x : Fin 2 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 then 1 else 0 :=
    ⟨idSig F.K d, List.mem_append_left _ (List.mem_singleton_self _), rfl, fun x => rfl⟩
  have eqL : ∃ σ ∈ Q.left, ∃ hσ : σ.arity = 3, ∀ x : Fin 3 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0 :=
    ⟨eqSig, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl,
      fun x => by
        apply F.complexEmbedding.injective
        show F.complexEmbedding ((PumpOne.sigOf F cube 3 eq3).table x) = _
        rw [PumpOne.sigOf_table F cube 3 eq3 eqMem]
        simp only [toB, eq3, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero,
          List.getD_cons_succ,
          EmbeddingLike.apply_eq_iff_eq]
        split_ifs <;> simp_all⟩
  have accQ : HolantAccess T (exactPresentation F Q) := by
    refine holantAccess_of_frameActual T F pal cube access hS hpal Ms hMs Q
      (fun σ hσ => ?_) (fun σ hσ => ?_)
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rcases List.mem_append.mp hσ with hσ | hσ
        · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hσ
          exact Or.inr ⟨l, rfl⟩
        · rw [List.mem_singleton.mp hσ]
          exact Or.inl ⟨eq3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun l hl =>
            PumpOne.signatureTensor_sigOf F cube 3 eq3 eqMem l hl⟩
      · exact Or.inl (of_decide_eq_true (List.mem_filter.mp hσ).2)
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rw [List.mem_singleton.mp hσ]; exact idSig_right
      · exact hright σ hσ
  let Q1 := Q.extend [cubeSig F cube A] []
  have acc1 : HolantAccess T (exactPresentation F Q1) :=
    holantAccess_appendPoint_holant T F cube Q idR eqL Ms
      (fun l => List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨l, rfl⟩)))
      A (hsub hA0) live accQ
  let weight : Fin pal'.left.length → Fin m × Bool → F.K := fun j => weightOf (F := F) grp (f j)
  have acc2 := holantAccess_appendTied_of_prime_holant T F cube Q1
    (by obtain ⟨σ, hσ, rest⟩ := idR; exact ⟨σ, List.mem_append_left _ hσ, rest⟩)
    (by obtain ⟨σ, hσ, rest⟩ := eqL; exact ⟨σ, List.mem_append_left _ hσ, rest⟩)
    grp prime hprime separate (List.mem_append_right _ (List.mem_singleton_self _)) acc1 weight
  have tiedZero : ∀ x y, tiedEdge grp (fun _ _ => (0 : ℂ)) x y = 0 := by
    intro x y
    simp only [tiedEdge, tiedWeight, Matrix.of_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, he⟩) rfl, zero_mul]
  refine holantAccess_of_subPalette T F _ pal' (fun σ hσ => ?_) (fun σ hσ => ?_) acc2
  · obtain ⟨j, rfl⟩ := List.get_of_mem hσ
    have tiedCase : ∀ w : Fin m → Bool → ℂ, (∀ g t, w g t ∈ coeffField F) →
        (pal'.left.get j).arity = 2 → (∀ x y, f j [x, y] = tiedEdge grp w x y) →
        pal'.left.get j ∈ (Q1.extend (List.ofFn fun j =>
          (⟨2, fun a => (Matrix.of fun x y => tiedBinaryWeight grp (weight j) x y)
            (cube (a 0)) (cube (a 1))⟩ : SymPlGH.Statement.Signature F.K d)) []).left := by
      intro w hw har hfw
      refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, ?_⟩)
      exact (eq_cubeSig (hfv j) har fun x y => by
        rw [Matrix.of_apply, weightOf_spec grp (f j) w hw hfw]).symm
    rcases hfB j with hp | ⟨f₀, hf₀, hmir⟩ | ⟨h3, heq⟩ | ⟨h2, hzero⟩ | ⟨h2, w, hw, htied⟩
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_filter.mpr
          ⟨hσ, decide_eq_true ⟨f j, Or.inl hp, hfv j⟩⟩)))
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_filter.mpr ⟨hσ,
          decide_eq_true ⟨f j, Or.inr (Or.inl ⟨f₀, hf₀, hmir⟩), hfv j⟩⟩)))
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_filter.mpr ⟨hσ,
          decide_eq_true ⟨f j, Or.inr (Or.inr (Or.inl ⟨h3, heq⟩)), hfv j⟩⟩)))
    · exact tiedCase (fun _ _ => 0) (fun _ _ => zero_mem _) h2 (fun x y => by rw [hzero, tiedZero])
    · exact tiedCase w hw h2 (fun x y => by rw [htied]; rfl)
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hσ))
end SymPlGH.Paper.Standalone.CSPHard
