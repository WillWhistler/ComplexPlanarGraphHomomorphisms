module

public import SymPlGH.Hardness.Sorted.HolantTied
public import SymPlGH.Hardness.Ordinary.CoefficientAccess
public import SymPlGH.Hardness.Ordinary.FieldDescentAccess
public import SymPlGH.Problem.PromisePayment

/-!
# A zero-free component point paid at the Holant level

Theorem 27.1 and Lemma 21.2, for palettes known through Holant
access. Let a palette have access, with the ternary equality on the left,
the identity on the right, and binary left labels `Ms`. A zero-free point
`A` of the all-ones component of the mixed frame of the `Ms` (the closure
of the values of plane two-terminal graphs over them) is paid as one more
left label (`atomPaletteAccess_appendPoint_holant`). As in the graph-level
payment (`exists_promisePaidMixedCofacialAllOnesPoint`): a finite roster of
zero-free graph values `B_l` in the component carries the relations of
`A`, so `A = ∏_l ψ_l(B_l)` entrywise for characters `ψ_l` of the
multiplicative group of `Qbar`, with values in a finite extension of the
exact field. The `B_l` are plane one-shore gadgets over the palette
(`OpenGraphWriter`) and are added by fixed substitution; each `ψ_l(B_l)`
is paid by product interpolation over the extension
(`HolantProductInterpolation`); their Hadamard product, a parallel graph
value, is added by fixed substitution; the access descends to the exact
field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.MixedTriangles
open PlanarHom.Complexity.MixedCode PlanarHom.ProductCompatibility
open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped Classical Matrix

/-- **Plane two-terminal graphs as one-shore gadgets** (the open form of
the graph writer of Lemma 21.5). Every value of a plane graph over binary
labels `Ms`, with its two terminals on the outer face, is realized over
every palette holding the labels `Ms` and the ternary equality on the left
and the identity on the right: vertices of degree `k ≥ 3` are chains of
`eq3`, of degree two the identity, of degree one an `eq3` with two legs
joined, isolated vertices the scalar `d`, and every edge its binary label
between two right identities. -/
def OpenGraphWriter : Prop :=
  ∀ {F : Type} [Field F] {d e b : ℕ} (cube : Fin d ≃ Cube e) (emb : F →+* ℂ)
    (palette : SymPlGH.Statement.Palette F d) (Ms : Fin b → CubeMatrix e F),
    (∀ l, LeftHas cube emb palette 2 (ofBinary ((Ms l).map emb))) →
    LeftHas cube emb palette 3 eq3 → IdentityRight palette →
    ∀ {B : CubeMatrix e F}, PlacedBinaryValue (Set.range Ms) ∅ B →
      Realized cube emb palette 2 (ofBinary (B.map emb))

variable {d : ℕ}

/-- The identity on the right as the structure used by realizations. -/
theorem HasIdentityRight.nonempty {K : Type} [Field K] {pal : SymPlGH.Statement.Palette K d}
    (h : HasIdentityRight pal) : Nonempty (IdentityRight pal) := by
  obtain ⟨σ, hσ, ar, tab⟩ := h
  obtain ⟨i, rfl⟩ := List.get_of_mem (show σ ∈ SymPlGH.Bridge.paletteSide pal true from hσ)
  exact ⟨⟨i, ar, tab⟩⟩

/-- A palette with the ternary equality on the left holds `eq3` on the left. -/
theorem HasEqualityLeft.left_has {K : Type} [Field K] {e : ℕ} {pal : SymPlGH.Statement.Palette K d}
    (h : HasEqualityLeft pal) (cube : Fin d ≃ Cube e) (emb : K →+* ℂ) :
    LeftHas cube emb pal 3 eq3 := by
  obtain ⟨⟨n, t⟩, hσ, ar, tab⟩ := h
  simp only at ar
  subst ar
  refine PumpOne.leftHas_of_mem cube emb pal hσ (fun a => ?_)
  have ta : t a = if a 0 = a 1 ∧ a 1 = a 2 then 1 else 0 := tab a
  show emb (t a) = _
  rw [ta]
  simp only [toB, eq3, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ,
    cube.injective.eq_iff, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  split_ifs <;> simp

/-- A binary signature appended on the left is held on the left. -/
theorem binSig_leftHas {e : ℕ} (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    {pal : SymPlGH.Statement.Palette F.K d} {M : CubeMatrix e F.K} (hM : binSig F cube M ∈ pal.left) :
    LeftHas cube F.complexEmbedding pal 2 (ofBinary (M.map F.complexEmbedding)) :=
  PumpOne.leftHas_of_mem cube F.complexEmbedding pal (σ := binSig F cube M) hM (fun a => by
    simp [binSig, toB, ofBinary, Matrix.map_apply, List.ofFn_succ])

/-- Mapping a palette along a ring homomorphism keeps the identity on the right. -/
theorem HasIdentityRight.map {K L : Type} [Field K] [Field L] {pal : SymPlGH.Statement.Palette K d}
    (h : HasIdentityRight pal) (φ : K →+* L) : HasIdentityRight (pal.map φ) := by
  obtain ⟨σ, hσ, ar, tab⟩ := h
  refine ⟨σ.map φ, List.mem_map.mpr ⟨σ, hσ, rfl⟩, ar, fun x => ?_⟩
  change φ (σ.table (x ∘ Fin.cast ar)) = _
  rw [tab x]
  split_ifs <;> simp

/-- Mapping a palette along a ring homomorphism keeps the ternary equality on the left. -/
theorem HasEqualityLeft.map {K L : Type} [Field K] [Field L] {pal : SymPlGH.Statement.Palette K d}
    (h : HasEqualityLeft pal) (φ : K →+* L) : HasEqualityLeft (pal.map φ) := by
  obtain ⟨σ, hσ, ar, tab⟩ := h
  refine ⟨σ.map φ, List.mem_map.mpr ⟨σ, hσ, rfl⟩, ar, fun x => ?_⟩
  change φ (σ.table (x ∘ Fin.cast ar)) = _
  rw [tab x]
  split_ifs <;> simp

/-- Placed binary values are monotone in the binary and ternary sets. -/
theorem placedBinaryValue_mono {X K : Type} [Fintype X] [Field K] {N N' : Set (Matrix X X K)}
    {T T' : Set ((Fin 3 → X) → K)} (hN : N ⊆ N') (hT : T ⊆ T') {B : Matrix X X K}
    (h : PlacedBinaryValue N T B) : PlacedBinaryValue N' T' B := by
  obtain ⟨b, t, M, A, binary, ternary, rest⟩ := h
  exact ⟨b, t, M, A, fun j => hN (binary j), fun j => hT (ternary j), rest⟩

/-- The Hadamard product of a finite family of labels is a placed value. -/
theorem placedBinaryValue_prod {X K : Type} [Fintype X] [Field K] {a : ℕ} (N : Fin a → Matrix X X K)
    (T : Set ((Fin 3 → X) → K)) :
    PlacedBinaryValue {Y | ∃ l, N l = Y} T (fun x y => ∏ l, N l x y) := by
  induction a with
  | zero => simpa using (PlacedBinaryValue.ones (neutral := {Y | ∃ l, N l = Y}) (ternary := T))
  | succ a ih =>
    have prev := placedBinaryValue_mono (N' := {Y | ∃ l, N l = Y}) (T' := T)
      (by rintro Y ⟨l, hl⟩; exact ⟨l.castSucc, hl⟩) subset_rfl (ih fun l => N l.castSucc)
    have last : PlacedBinaryValue {Y | ∃ l, N l = Y} T (N (Fin.last a)) :=
      PlacedBinaryValue.of_binary (PlanarBinaryGraphValue.of_label _ _ ⟨Fin.last a, rfl⟩)
    have h := prev.hadamard last
    have eqm : (fun x y => ∏ l, N l x y) = (fun x y => ∏ l : Fin a, N l.castSucc x y) ⊙ N (Fin.last a) := by
      funext x y
      simp [Fin.prod_univ_castSucc, Matrix.hadamard]
    rw [eqm]
    exact h

/-- The binary signature of each matrix of a family lies in the list of their signatures. -/
theorem binSig_mem_ofFn {e a : ℕ} (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (B : Fin a → CubeMatrix e F.K) (l : Fin a) :
    binSig F cube (B l) ∈ List.ofFn fun i => binSig F cube (B i) :=
  List.mem_ofFn.mpr ⟨l, rfl⟩

/-- Realized graph values of a palette are added by fixed substitution. -/
theorem atomPaletteAccess_extend_graphValues (writer : OpenGraphWriter)
    {h e b a : ℕ} (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    (cube : Fin d ≃ Cube e) (pal : SymPlGH.Statement.Palette F.K d)
    (idRight : HasIdentityRight pal) (eqLeft : HasEqualityLeft pal)
    (Ms : Fin b → CubeMatrix e F.K) (hMs : ∀ l, binSig F cube (Ms l) ∈ pal.left)
    (B : Fin a → CubeMatrix e F.K) (placed : ∀ i, PlacedBinaryValue {X | ∃ l, Ms l = X} ∅ (B i))
    (access : AtomPaletteAccess host (exactPresentation F pal)) :
    AtomPaletteAccess host (exactPresentation F (pal.extend (List.ofFn fun i => binSig F cube (B i)) [])) := by
  have h := atomPaletteAccess_extend_realized host (exactPresentation F pal) F.complexEmbedding cube
    (List.ofFn fun i => binSig F cube (B i)) (fun σ hσ => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hσ
      refine ⟨ofBinary ((B i).map F.complexEmbedding),
        writer cube F.complexEmbedding pal Ms (fun l => binSig_leftHas F cube (hMs l))
          (eqLeft.left_has cube F.complexEmbedding) idRight.nonempty.some (placed i), fun x => ?_⟩
      simp [binSig, toB, ofBinary, Matrix.map_apply, List.ofFn_succ]; rfl) access
  exact h

/-- **A zero-free component point is paid, at the Holant level**
(for Theorem 37.6). -/
theorem atomPaletteAccess_appendPoint_holant (interp : HolantProductInterpolation)
    (writer : OpenGraphWriter)
    {h e b : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e) (pal : SymPlGH.Statement.Palette F.K d)
    (idRight : HasIdentityRight pal) (eqLeft : HasEqualityLeft pal)
    (Ms : Fin b → CubeMatrix e F.K) (hMs : ∀ l, binSig F cube (Ms l) ∈ pal.left)
    (A : CubeMatrix e F.K)
    (member : A ∈ matrixAllOnesComponent
      (mixedFrame {X | ∃ l, (fun _ : Fin b => (0 : ℤ)) l = 0 ∧ Ms l = X}
        (Set.range (Code.cycleTable Ms (Fin.elim0 : Fin 0 → Fin 3 → Fin b))))
      (mixedFrame_ones _ _))
    (zeroFree : ∀ x y, A x y ≠ 0)
    (access : SymPlGH.Hardness.Sorted.AtomPaletteAccess host (exactPresentation F pal)) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host
      (exactPresentation F (pal.extend [binSig F cube A] [])) := by
  let _ : CharZero F.K := F.charZero
  let _ : NumberField F.K := F.numberField
  let Nset : Set (CubeMatrix e F.K) := {X | ∃ l, (fun _ : Fin b => (0 : ℤ)) l = 0 ∧ Ms l = X}
  let T := Set.range (Code.cycleTable Ms (Fin.elim0 : Fin 0 → Fin 3 → Fin b))
  let W := mixedFrame Nset T
  let actual := {B | PlacedBinaryValue Nset T B}
  let _ : TopologicalSpace (CubeMatrix e F.K) := matrixFrameTopology (Cube e) F.K
  obtain ⟨a, roster, belongs, tests⟩ := exists_allOnesComponent_unitRoster W actual
    (mixedFrame_ones Nset T) isClosed_closure (fun _ x _ y => mixedFrame_hadamard Nset T x y)
    (fun _ live => subset_closure live) subset_rfl
  let B (i : Fin a) : CubeMatrix e F.K := fun x y => roster i (x, y)
  have placed (i : Fin a) : PlacedBinaryValue {X | ∃ l, Ms l = X} ∅ (B i) := by
    obtain ⟨Tm, ht, entries⟩ := belongs i
    have same : Tm = B i := matrixCoordinates_injective entries
    have hp : PlacedBinaryValue Nset T (B i) := same ▸ ht.2
    refine placedBinaryValue_mono (by rintro X ⟨l, -, hl⟩; exact ⟨l, hl⟩) ?_ hp
    rintro _ ⟨j, _⟩
    exact j.elim0
  -- the roster as left labels over the exact field
  let pal₁ := pal.extend (List.ofFn fun i => binSig F cube (B i)) []
  have access₁ : AtomPaletteAccess host (exactPresentation F pal₁) :=
    atomPaletteAccess_extend_graphValues writer host F cube pal idRight eqLeft Ms hMs B placed access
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
    change F.intoQbar (A x y) = ∏ l, (factors l (lift (roster l (x, y))) : AlgebraicClosure ℚ) at exactProduct
    change (∏ l, ψ l (F.intoQbar (B l x y))) = F.intoQbar (A x y)
    rw [exactProduct]
    apply Finset.prod_congr rfl
    intro l _
    exact zeroExtendedUnitCharacter_unit (factors l) (lift (roster l (x, y)))
  -- lift to the extension field
  let palE := pal₁.map embed.toRingHom
  have accessE : AtomPaletteAccess host (exactPresentation E palE) :=
    SymPlGH.Hardness.Ordinary.atomPaletteAccess_of_fieldEmbedding host (exactPresentation F pal₁)
      (exactPresentation E palE) embed rfl access₁
  have idE : HasIdentityRight palE := (idRight.extend _ []).map embed.toRingHom
  have eqE : HasEqualityLeft palE := (eqLeft.extend _ []).map embed.toRingHom
  let Bc (l : Fin a) : Fin d → Fin d → E.K := fun x y => embed (B l (cube x) (cube y))
  let Nc (l : Fin a) : Fin d → Fin d → E.K := fun x y => N l (cube x) (cube y)
  have hB (l : Fin a) : binaryOfColours (Bc l) ∈ palE.left :=
    List.mem_map.mpr ⟨binSig F cube (B l), List.mem_append_right _ (binSig_mem_ofFn F cube B l), rfl⟩
  have products (l : Fin a) :
      HasProductMaps (fun p : Fin d × Fin d => Bc l p.1 p.2) (fun p => Nc l p.1 p.2) :=
    hasProductMaps_of_embedded_monoidWithZeroHom E.intoQbar _ _ (ψ l) (fun _ => rfl)
  have zero (l : Fin a) (x y : Fin d) (hz : Bc l x y = 0) : Nc l x y = 0 := by
    apply E.intoQbar.injective
    change ψ l (F.intoQbar (B l (cube x) (cube y))) = E.intoQbar 0
    have vanishes : B l (cube x) (cube y) = 0 := embed.injective (hz.trans (map_zero embed).symm)
    rw [vanishes, map_zero, map_zero, map_zero]
  let palN := palE.extend (List.ofFn fun l => binaryOfColours (Nc l)) []
  have accessN : AtomPaletteAccess host (exactPresentation E palN) :=
    atomPaletteAccess_appendFamily_of_interpolation interp host E palE Bc Nc hB eqE idE zero products
      accessE
  -- the Hadamard product of the interpolated tables
  have hN (l : Fin a) : binSig E cube (N l) ∈ palN.left :=
    List.mem_append_right _ (List.mem_ofFn.mpr ⟨l, rfl⟩)
  let H : CubeMatrix e E.K := fun x y => ∏ l, N l x y
  have placedH : PlacedBinaryValue {X | ∃ l, N l = X} ∅ H := placedBinaryValue_prod N ∅
  let AE : CubeMatrix e E.K := A.map embed
  have accessA := atomPaletteAccess_extend_graphValues writer host E cube palN
    (idE.extend _ []) (eqE.extend _ []) N hN (fun _ : Fin 1 => H) (fun _ => placedH) accessN
  have readH : H = AE := by
    funext x y
    exact resultRead x y
  -- restrict to the image of the target palette and descend
  let sub := (pal.extend [binSig F cube A] []).map embed.toRingHom
  have accessSub : AtomPaletteAccess host (exactPresentation E sub) := by
    refine atomPaletteAccess_of_subPalette host E _ sub (fun σ hσ => ?_) (fun σ hσ => ?_) accessA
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
      simpa [palN, palE, pal₁, SymPlGH.Statement.Palette.map, SymPlGH.Statement.Palette.extend] using
        List.mem_map.mp hσ
  exact SymPlGH.Hardness.Ordinary.atomPaletteAccess_of_fieldDescent host
    (exactPresentation F (pal.extend [binSig F cube A] [])) (exactPresentation E sub) embed rfl accessSub

end SymPlGH.Hardness.Sorted.Cycles
