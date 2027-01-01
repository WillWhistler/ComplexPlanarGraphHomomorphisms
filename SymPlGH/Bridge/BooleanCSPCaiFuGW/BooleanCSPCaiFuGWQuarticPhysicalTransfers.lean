module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticParallelLinks
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticOrbitMatrices

/-!
# Literal planar transfers for the quartic orbit

M₄ uses a direct generator in parallel with the path through the
M₂,₂ diagonal factor. M₅ uses three consecutive doubled links.
The two leading generators produce the same ordered input and
output shores as the M₁ transfer.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykQuartic

open SymPlGH.Statement
open scoped Matrix

variable {K : Type} [Field K]

abbrev CopyEnds (a b : K) :=
  PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 4 => true)

/-- The boundaries carrying a transfer. -/
abbrev TransferBoundary (a b : K) :=
  PaletteFormalBoundary (guoWilliamsF2Palette a b) ![false,false,true,true]

private theorem generator_symm (a b : K) (i j : Fin 2) :
    guoWilliamsGenerator a b i j = guoWilliamsGenerator a b j i := by
  fin_cases i <;> fin_cases j <;> simp [guoWilliamsGenerator]

private theorem diagonal_symm (a b : K) (i j : Fin 2) :
    guoWilliamsDiagonal a b i j = guoWilliamsDiagonal a b j i := by
  fin_cases i <;> fin_cases j <;> simp [guoWilliamsDiagonal]

private theorem generatorBox_value (a b : K) (i j : Fin 2) :
    (guoWilliamsF2GeneratorBoundary a b).sourceValue ![i,j] =
      guoWilliamsGenerator a b i j :=
  congrFun (guoWilliamsF2GeneratorBoundary_sourceValue a b) ![i,j]

private theorem generatorBox_circles (a b : K) :
    (guoWilliamsF2GeneratorBoundary a b).gadget.shape.circles = 0 :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _

private theorem copyFour_circles (a b : K) :
    (guoWilliamsF2DegreeFourEq a b).gadget.shape.circles = 0 :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _

/-- The table of the wrapped `M₂₂` transfer. -/
def wrappedM22Table (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  guoWilliamsGenerator a b * guoWilliamsDiagonal (a ^ 3 + b) (a + b ^ 3) * guoWilliamsGenerator a b

/-- The wrapped `M22` table is symmetric. -/
theorem wrappedM22Table_symm (a b : K) (i j : Fin 2) :
    wrappedM22Table a b i j = wrappedM22Table a b j i := by
  fin_cases i <;> fin_cases j <;>
    simp [wrappedM22Table, Matrix.mul_apply, Fin.sum_univ_two, guoWilliamsDiagonal, guoWilliamsGenerator] <;> ring

/-- The `m4` weight is symmetric. -/
theorem m4Weight_symmetric (a b : K) (i j : Fin 2) :
    m4Weight a b i j = m4Weight a b j i := by
  change guoWilliamsGenerator a b i j * wrappedM22Table a b i j =
    guoWilliamsGenerator a b j i * wrappedM22Table a b j i
  rw [generator_symm a b i j, wrappedM22Table_symm a b i j]

/-- The `m5` weight is symmetric. -/
theorem m5Weight_symmetric (a b : K) (i j : Fin 2) :
    m5Weight a b i j = m5Weight a b j i := by
  fin_cases i <;> fin_cases j <;>
    simp [m5Weight, doubledWeight, Matrix.mul_apply, Fin.sum_univ_two, guoWilliamsGenerator] <;> ring

/-- The right generator path through the physical M₂,₂ left diagonal. -/
def wrappedM22 (P : Presentation 2) (a b : P.K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false) :=
  let G := guoWilliamsF2GeneratorBoundary a b
  guoWilliamsPhysicalPrepend (guoWilliamsGeneratorPresentation P a b)
    G G (guoWilliamsFourM22Factor P a b)

/-- The wrapped `M22` gadget at `(i, j)` has value `wrappedM22Table a b i j`. -/
theorem wrappedM22_value (P : Presentation 2) (a b : P.K) (i j : Fin 2) :
    (wrappedM22 P a b).sourceValue ![i,j] = wrappedM22Table a b i j := by
  let Q := guoWilliamsGeneratorPresentation P a b
  let G := guoWilliamsF2GeneratorBoundary a b
  let C := guoWilliamsGenerator a b
  let D := guoWilliamsFourM22Factor P a b
  let diagonal := guoWilliamsDiagonal (a ^ 3 + b) (a + b ^ 3)
  have g (p : Fin 2 → Fin 2) : G.sourceValue p = C (p 0) (p 1) :=
    congrFun (guoWilliamsF2GeneratorBoundary_sourceValue a b) p
  have d (p : Fin 2 → Fin 2) : D.sourceValue p = diagonal (p 0) (p 1) := by
    have order : (![p 0,p 1] : Fin 2 → Fin 2) = p := by
      funext k
      fin_cases k <;> rfl
    rw [← order]
    simpa [D, diagonal, add_comm] using guoWilliamsFourM22Factor_value P a b (p 0) (p 1)
  exact guoWilliamsPhysicalPrepend_value Q G G D C C diagonal g g d
    (generator_symm a b) (diagonal_symm (a ^ 3 + b) (a + b ^ 3)) ![i,j]

/-- The wrapped `M22` gadget uses only allowed labels. -/
theorem wrappedM22_usesLabels (P : Presentation 2) (a b : P.K)
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4)) (gen : allowed (true, 0)) :
    (wrappedM22 P a b).UsesLabels allowed := by
  unfold wrappedM22
  have genUses := guoWilliamsF2GeneratorBoundary_usesLabels a b gen
  exact guoWilliamsPhysicalPrepend_usesLabels (guoWilliamsGeneratorPresentation P a b)
    _ _ _ genUses genUses (guoWilliamsFourM22Factor_usesLabels P a b eqFour gen)

/-- The wrapped `M22` gadget has no circles. -/
theorem wrappedM22_circles (P : Presentation 2) (a b : P.K) :
    (wrappedM22 P a b).gadget.shape.circles = 0 := by
  have circles := guoWilliamsPhysicalPrepend_circles (guoWilliamsGeneratorPresentation P a b)
    (guoWilliamsF2GeneratorBoundary a b) (guoWilliamsF2GeneratorBoundary a b)
    (guoWilliamsFourM22Factor P a b)
  simpa only [wrappedM22, generatorBox_circles, guoWilliamsFourM22Factor_circles, Nat.zero_add] using circles

def m4Ends (P : Presentation 2) (a b : P.K) : CopyEnds a b :=
  joinParallelLink (guoWilliamsF2DegreeFourEq a b)
    (parallelLink a b (guoWilliamsF2GeneratorBoundary a b) (wrappedM22 P a b))

private theorem m4Ends_value (P : Presentation 2) (a b : P.K) (i j u v : Fin 2) :
    (m4Ends P a b).sourceValue ![i,j,u,v] = pairedCopyTensor (m4Weight a b) i j u v := by
  have value := joinParallelLink_pairedCopyTensor a b
    (guoWilliamsF2DegreeFourEq a b) (guoWilliamsF2GeneratorBoundary a b) (wrappedM22 P a b)
    1 (guoWilliamsGenerator a b) (wrappedM22Table a b)
    (copyFour_pairedCopyTensor a b) (generatorBox_value a b) (wrappedM22_value P a b) i j u v
  rw [one_mul] at value
  have weight : Matrix.of (fun k l => guoWilliamsGenerator a b l k * wrappedM22Table a b l k) =
      m4Weight a b := by
    ext k l
    exact m4Weight_symmetric a b l k
  rw [weight] at value
  exact value

def doubledChain (a b : K) : ℕ → CopyEnds a b
  | 0 => guoWilliamsF2DegreeFourEq a b
  | n + 1 =>
    let G := guoWilliamsF2GeneratorBoundary a b
    joinParallelLink (doubledChain a b n) (parallelLink a b G G)

private theorem doubledChain_value (a b : K) (n : ℕ) (i j u v : Fin 2) :
    (doubledChain a b n).sourceValue ![i,j,u,v] = pairedCopyTensor (doubledWeight a b ^ n) i j u v := by
  induction n generalizing i j u v with
  | zero => simpa only [doubledChain, pow_zero] using copyFour_pairedCopyTensor a b i j u v
  | succ n ih =>
    let G := guoWilliamsF2GeneratorBoundary a b
    have value := joinParallelLink_pairedCopyTensor a b (doubledChain a b n) G G
      (doubledWeight a b ^ n) (guoWilliamsGenerator a b) (guoWilliamsGenerator a b)
      ih (generatorBox_value a b) (generatorBox_value a b) i j u v
    have weight : Matrix.of (fun k l => guoWilliamsGenerator a b l k * guoWilliamsGenerator a b l k) =
        doubledWeight a b := by
      ext k l
      simp [doubledWeight, generator_symm a b l k, pow_two]
    rw [weight] at value
    simpa only [doubledChain, pow_succ] using value

def withLeadingGenerators (a b : K) (host : CopyEnds a b) : TransferBoundary a b :=
  let G := guoWilliamsF2GeneratorBoundary a b
  ((host.attachTwoPortAtFirst G (by decide)).attachTwoPortAtLast G (by decide)).relabelColour (by
    funext i
    fin_cases i <;> decide)

private theorem withLeadingGenerators_value (a b : K) (host : CopyEnds a b)
    (W : Matrix (Fin 2) (Fin 2) K)
    (value : ∀ i j u v : Fin 2, host.sourceValue ![i,j,u,v] = pairedCopyTensor W i j u v)
    (symmetric : ∀ i j : Fin 2, W i j = W j i)
    (x y u v : Fin 2) :
    (withLeadingGenerators a b host).sourceValue ![x,y,v,u] =
      guoWilliamsGenerator a b x u * guoWilliamsGenerator a b y v * W u v := by
  calc
    _ = W v u * guoWilliamsGenerator a b v y * guoWilliamsGenerator a b u x := by
      first | rw [withLeadingGenerators, PaletteFormalBoundary.sourceValue_relabelColour, attachLast_four_value] | (rw [withLeadingGenerators]; dsimp only; rw [PaletteFormalBoundary.sourceValue_relabelColour, attachLast_four_value])
      simp_rw [attachFirst_four_value, value, generatorBox_value, pairedCopyTensor]
      fin_cases u <;> fin_cases v <;> simp [Fin.sum_univ_two]
    _ = _ := by
      rw [symmetric v u, generator_symm a b v y, generator_symm a b u x]
      ring

private theorem withLeadingGenerators_usesLabels (a b : K) (host : CopyEnds a b)
    {allowed : Bool × ℕ → Prop} (hostUses : host.UsesLabels allowed) (gen : allowed (true, 0)) :
    (withLeadingGenerators a b host).UsesLabels allowed := by
  have genUses := guoWilliamsF2GeneratorBoundary_usesLabels a b gen
  unfold withLeadingGenerators
  exact PaletteFormalBoundary.usesLabels_relabelColour _
    (PaletteFormalBoundary.usesLabels_attachTwoPortAtLast
      (PaletteFormalBoundary.usesLabels_attachTwoPortAtFirst hostUses genUses (by decide)) genUses (by decide))

private theorem withLeadingGenerators_boundaryVertexEnded (a b : K) (host : CopyEnds a b) :
    (withLeadingGenerators a b host).gadget.shape.BoundaryVertexEnded := by
  unfold withLeadingGenerators
  rw [relabelColour_vertexEnded]
  let G := guoWilliamsF2GeneratorBoundary a b
  let first := host.attachTwoPortAtFirst G (by decide)
  have firstEnded : first.gadget.shape.BoundaryVertexEnded :=
    attachFirst_boundaryVertexEnded (guoWilliamsF2Palette a b) (n := 3) host G (by decide)
      host.uniform_boundaryVertexEnded G.uniform_boundaryVertexEnded
  exact attachLast_boundaryVertexEnded (guoWilliamsF2Palette a b) (n := 3) first G (by decide)
    firstEnded G.uniform_boundaryVertexEnded

private theorem withLeadingGenerators_circles (a b : K) (host : CopyEnds a b) :
    (withLeadingGenerators a b host).gadget.shape.circles = host.gadget.shape.circles := by
  let G := guoWilliamsF2GeneratorBoundary a b
  let first := host.attachTwoPortAtFirst G (by decide)
  have firstEnded : first.gadget.shape.BoundaryVertexEnded :=
    attachFirst_boundaryVertexEnded (guoWilliamsF2Palette a b) (n := 3) host G (by decide)
      host.uniform_boundaryVertexEnded G.uniform_boundaryVertexEnded
  unfold withLeadingGenerators
  rw [PaletteFormalBoundary.relabelColour_circles,
    attachLast_circles (guoWilliamsF2Palette a b) first G (by decide)
      firstEnded G.uniform_boundaryVertexEnded,
    attachFirst_circles (guoWilliamsF2Palette a b) host G (by decide)
      host.uniform_boundaryVertexEnded G.uniform_boundaryVertexEnded]
  rw [show G.gadget.shape.circles = 0 from generatorBox_circles a b]
  simp

/-- The planar boundary of the fourth transfer. -/
def physicalM4 (P : Presentation 2) (a b : P.K) : TransferBoundary a b :=
  withLeadingGenerators a b (m4Ends P a b)

/-- The planar boundary of the fifth transfer. -/
def physicalM5 (a b : K) : TransferBoundary a b :=
  withLeadingGenerators a b (doubledChain a b 3)

/-- The physical `M4` gadget at `![x, y, v, u]` is `G x u * G y v * m4Weight a b u v`, where `G` is
    the Guo–Williams generator. -/
theorem physicalM4_value (P : Presentation 2) (a b : P.K) (x y u v : Fin 2) :
    (physicalM4 P a b).sourceValue ![x,y,v,u] =
      guoWilliamsGenerator a b x u * guoWilliamsGenerator a b y v * m4Weight a b u v :=
  withLeadingGenerators_value a b _ _ (m4Ends_value P a b) (m4Weight_symmetric a b) x y u v

/-- The physical `M5` gadget at `![x, y, v, u]` is `G x u * G y v * m5Weight a b u v`, where `G` is
    the Guo–Williams generator. -/
theorem physicalM5_value (a b : K) (x y u v : Fin 2) :
    (physicalM5 a b).sourceValue ![x,y,v,u] =
      guoWilliamsGenerator a b x u * guoWilliamsGenerator a b y v * m5Weight a b u v := by
  have chain (i j r s : Fin 2) := doubledChain_value a b 3 i j r s
  have weight : doubledWeight a b ^ 3 = m5Weight a b := by simp [m5Weight, pow_succ]
  simp_rw [weight] at chain
  exact withLeadingGenerators_value a b _ _ chain (m5Weight_symmetric a b) x y u v

/-- The physical `M4` gadget uses only allowed labels. -/
theorem physicalM4_usesLabels (P : Presentation 2) (a b : P.K)
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4)) (gen : allowed (true, 0)) :
    (physicalM4 P a b).UsesLabels allowed := by
  apply withLeadingGenerators_usesLabels _ _ _ (gen := gen)
  exact joinParallelLink_usesLabels _ _ (guoWilliamsF2DegreeFourEq_usesLabels a b eqFour)
    (parallelLink_usesLabels a b _ _ eqFour
      (guoWilliamsF2GeneratorBoundary_usesLabels a b gen) (wrappedM22_usesLabels P a b eqFour gen))

/-- The physical `M5` gadget uses only allowed labels. -/
theorem physicalM5_usesLabels (a b : K)
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4)) (gen : allowed (true, 0)) :
    (physicalM5 a b).UsesLabels allowed := by
  have genUses := guoWilliamsF2GeneratorBoundary_usesLabels a b gen
  have chain (n : ℕ) : (doubledChain a b n).UsesLabels allowed := by
    induction n with
    | zero => exact guoWilliamsF2DegreeFourEq_usesLabels a b eqFour
    | succ n ih =>
      exact joinParallelLink_usesLabels _ _ ih (parallelLink_usesLabels a b _ _ eqFour genUses genUses)
  exact withLeadingGenerators_usesLabels a b _ (chain 3) gen

/-- Every boundary point of the physical `M4` gadget ends at a vertex. -/
theorem physicalM4_boundaryVertexEnded (P : Presentation 2) (a b : P.K) :
    (physicalM4 P a b).gadget.shape.BoundaryVertexEnded :=
  withLeadingGenerators_boundaryVertexEnded a b _

/-- Every boundary point of the physical `M5` gadget ends at a vertex. -/
theorem physicalM5_boundaryVertexEnded (a b : K) :
    (physicalM5 a b).gadget.shape.BoundaryVertexEnded :=
  withLeadingGenerators_boundaryVertexEnded a b _

/-- The physical `M4` gadget has no closed circles. -/
theorem physicalM4_circles (P : Presentation 2) (a b : P.K) :
    (physicalM4 P a b).gadget.shape.circles = 0 := by
  rw [physicalM4, withLeadingGenerators_circles, m4Ends, joinParallelLink_circles _ _
      (parallelLink_boundaryVertexEnded a b _ _),
    parallelLink_circles, copyFour_circles, wrappedM22_circles, generatorBox_circles]

/-- The physical `M5` gadget has no closed circles. -/
theorem physicalM5_circles (a b : K) :
    (physicalM5 a b).gadget.shape.circles = 0 := by
  have chain (n : ℕ) : (doubledChain a b n).gadget.shape.circles = 0 := by
    induction n with
    | zero => exact copyFour_circles a b
    | succ n ih =>
      rw [doubledChain, joinParallelLink_circles _ _ (parallelLink_boundaryVertexEnded a b _ _),
        parallelLink_circles, generatorBox_circles, ih]
  exact (withLeadingGenerators_circles a b _).trans (chain 3)

end SymPlGH.Bridge.KowalczykQuartic
