module

public import SymPlGH.Even.Direct.Tag3.Tag3GrowthAux

/-!
# The counts of the move of tag 3

Theorem 14.10 and Lemma 14.23 (the count). The move of tag 3 on a
white bigon of a route-typed shape writes no decoder; its physical nodes grow by a fixed multiple of the darts of the
live map and the decoders (a strip at every corner of the segment, the strips of the clearings at the two vertices);
its macro size (the nodes and twice the ribbons of a well-formed drawing) and its ribbons by a fixed multiple of the
darts, the physical nodes and the decoders; its words by a square and the constructors of its recipes by a cube of
these and of the macro size, the factor of the words being the square of the number of vacuum letters (the cube is
that of the fusion of the interior, Lemma 14.23: `FoldedExtraction.fusedOwner_recipe`) (`Shape.tag3State_counts`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- If `X ≤ 403 * Z`, then `X ^ 3 ≤ 65450827 * Z ^ 3`. -/
theorem cube_step (Z X : ℕ) (h : X ≤ 403 * Z) : X ^ 3 ≤ 65450827 * Z ^ 3 := by
  calc X ^ 3 ≤ (403 * Z) ^ 3 := Nat.pow_le_pow_left h 3
    _ = 65450827 * Z ^ 3 := by ring

/-- If `X ≤ 403 * Z`, then `50 * (V + 1) ^ 2 * X ^ 2 ≤ 8120450 * ((V + 1) ^ 2 * Z ^ 2)`. -/
theorem square_step (V Z X : ℕ) (h : X ≤ 403 * Z) :
    50 * (V + 1) ^ 2 * X ^ 2 ≤ 8120450 * ((V + 1) ^ 2 * Z ^ 2) := by
  calc 50 * (V + 1) ^ 2 * X ^ 2 ≤ 50 * (V + 1) ^ 2 * (403 * Z) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = 8120450 * ((V + 1) ^ 2 * Z ^ 2) := by ring

/-- `Z` is at most the square bound. -/
theorem lin_le_square (V Z : ℕ) (hZ : 1 ≤ Z) : Z ≤ (V + 1) ^ 2 * Z ^ 2 := by
  have : 1 ≤ (V + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have : Z ≤ Z ^ 2 := by nlinarith
  nlinarith

/-- `Z` is at most its cube. -/
theorem lin_le_cube (Z : ℕ) (hZ : 1 ≤ Z) : Z ≤ Z ^ 3 := by
  have : Z ≤ Z ^ 2 := by nlinarith
  nlinarith

/-- An arithmetic bound used for the inner counts of the move of tag 3. -/
theorem arith_inner {PO O IO RC NC R₀ N₀ A L S nb n P nv Dd : ℕ} (hPO : PO ≤ 2 * RC) (hO : O ≤ NC) (hIO : IO ≤ PO)
    (hRC : RC ≤ R₀ + (0 + 20 * (L + S + nb + 4))) (hNC : NC ≤ N₀ + (0 + 20 * (L + S + nb + 4))) (hA : A = N₀ + 2 * R₀)
    (hP : P = nb + nv + S + L) : PO + O + IO + 3 ≤ 403 * (n + P + Dd + A + 1) := by
  omega

/-- An arithmetic bound used for the move of tag 3. -/
theorem le_Z (n P Dd A : ℕ) : n + P + 1 ≤ n + P + Dd + A + 1 := by omega

/-- An arithmetic bound used for the move of tag 3. -/
theorem le_Z' (n P Dd A : ℕ) : n + Dd + 1 ≤ n + P + Dd + A + 1 := by omega

/-- The decoder count after the move is at most the decoder count. -/
theorem arith_dec {DU D₂ LG L Dd : ℕ} (h₁ : DU ≤ D₂) (h₂ : D₂ = LG) (h₃ : LG = L) (h₄ : Dd = L) : DU ≤ Dd := by
  omega

/-- An arithmetic bound used for the physical count of the move of tag 3. -/
theorem arith_phys {PU P₂ P nb nv SG S LG L O seg LG1 L1 Dd n : ℕ} (hU : PU ≤ P₂ + O + 3 * seg + 3)
    (h₂ : P₂ = nb + nv + SG + LG) (h₀ : P = nb + nv + S + L) (hS : SG ≤ S + 2 * nb + 10) (hL : LG = L) (hO : O ≤ 3)
    (hseg : seg ≤ nb + LG1) (h₁ : LG1 = L1) (hD : Dd = L1) (hnb : nb ≤ n) : PU ≤ P + 16 * (n + Dd + 1) := by
  omega

/-- An arithmetic bound used for the macro size of the move of tag 3. -/
theorem arith_macro {AU NU RU A N₀ R₀ O seg IO S L nb n Dd P nv LG1 L1 : ℕ} (hAU : AU = NU + 2 * RU)
    (hA : A = N₀ + 2 * R₀) (hN : NU ≤ N₀ + (0 + 20 * (L + S + nb + 4) + 15 + (O + 3 * seg + 3)))
    (hR : RU ≤ R₀ + (0 + 20 * (L + S + nb + 4) + 8 + (IO + 4 * seg + 2))) (hO : O ≤ 3) (hseg : seg ≤ nb + LG1)
    (h₁ : LG1 = L1) (hD : Dd = L1) (hIO : IO ≤ S + 2 * nb + 9) (hP : P = nb + nv + S + L) (hnb : nb ≤ n) :
    AU ≤ A + 300 * (n + P + Dd + 1) := by
  omega

/-- An arithmetic bound used for the ribbons of the move of tag 3. -/
theorem arith_ribbons {RU R₀ L S nb IO seg LG1 L1 Dd P nv n : ℕ}
    (hR : RU ≤ R₀ + (0 + 20 * (L + S + nb + 4) + 8 + (IO + 4 * seg + 2))) (hseg : seg ≤ nb + LG1)
    (h₁ : LG1 = L1) (hD : Dd = L1) (hIO : IO ≤ S + 2 * nb + 9) (hP : P = nb + nv + S + L) (hnb : nb ≤ n) :
    RU ≤ R₀ + 300 * (n + P + Dd + 1) := by
  omega

/-- An arithmetic bound used for the words of the move of tag 3. -/
theorem arith_words {WU W₀ L S nb Q X2 VZ Z IO n P nv : ℕ}
    (hW : WU ≤ W₀ + (1 + 20 * (L + S + nb + 4) + (2 * X2 + 7 + 2 * Q) + 1)) (hX : X2 ≤ 8120450 * VZ) (hZ : Z ≤ VZ)
    (hQ : IO = Q) (hIO : IO ≤ S + 2 * nb + 9) (hP : P = nb + nv + S + L) (hnb : nb ≤ n) (hZ' : n + P + 1 ≤ Z) :
    WU ≤ W₀ + 17000000 * VZ := by
  omega

/-- An arithmetic bound used for the recipes of the move of tag 3. -/
theorem arith_recipes {RU RG Rr RO RC RCm Rs cubeX Z3 seg nb Dd LG1 L1 n Z : ℕ} (hU : RU = RG + 5 * seg)
    (hG : RG ≤ Rr + RO + 1212 * cubeX + 22) (hC : RC = RO + Rr) (hCm : RCm = RC) (hCs : RCm ≤ Rs + (0 + 70))
    (hcube : cubeX ≤ 65450827 * Z3) (hZ3 : Z ≤ Z3) (hseg : seg ≤ nb + LG1) (h₁ : LG1 = L1) (hD : Dd = L1)
    (hnb : nb ≤ n) (hZ : n + Dd + 1 ≤ Z) : RU ≤ Rs + 80000000000 * Z3 := by
  omega

/-- **The counts of the move of tag 3** (Theorem 14.10 and Lemma 14.23): at the drawing data of a
route-typed shape, the move writes
no decoder; its physical nodes grow by at most sixteen times the darts of the live map and the decoders; its macro size
and its ribbons by at most three hundred times the darts, the physical nodes and the decoders; its words by a square
and the constructors of its recipes by a cube of these and of the macro size, the square with the factor of the square
of the number of vacuum letters. -/
theorem Shape.tag3State_counts [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf) :
    T.decoderNodeCount (T.tag3State X M hostIn legs root stem fringe d s).1 ≤ T.decoderNodeCount s.1 ∧
    T.physNodeCount (T.tag3State X M hostIn legs root stem fringe d s).1 ≤
      T.physNodeCount s.1 + 16 * (M.count + T.decoderNodeCount s.1 + 1) ∧
    (T.tag3State X M hostIn legs root stem fringe d s).1.macroSize ≤
      s.1.macroSize + 300 * (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + 1) ∧
    (T.tag3State X M hostIn legs root stem fringe d s).1.2.1.length ≤
      s.1.2.1.length + 300 * (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + 1) ∧
    (T.tag3State X M hostIn legs root stem fringe d s).1.1.length ≤ s.1.1.length +
      17000000 * ((X.vacLetters.length + 1) ^ 2 *
        (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + s.1.macroSize + 1) ^ 2) ∧
    recipeSum (T.tag3State X M hostIn legs root stem fringe d s).1.2.2 ≤ recipeSum s.1.2.2 +
      80000000000 * (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + s.1.macroSize + 1) ^ 3 := by
  obtain ⟨⟨pDB, qDB, qSB, pSB⟩, -, -, -⟩ := bg.byShore col sh
  obtain ⟨rest, -, -, shape₂, W₂, F₂, CA, att, -, -, Wc, hold, -⟩ :=
    Shape.tag3Gather_next T X entrance M s hostIn legs physical old shape col sh bg P FR typed vacOne vacTypes
      vacPorts cupsOld W F
  have e : T.tag3State X M hostIn legs root stem fringe d s =
      T.tag3StateFrom X M (clearData₀ s hostIn legs old root stem fringe rf) d rest s :=
    T.tag3StateFrom_eq X M (clearData₀_sameCore s hostIn legs [] old root stem fringe (fun _ => 0) rf) d [] rest s
  rw [e]
  generalize hD₀ : clearData₀ s hostIn legs old root stem fringe rf = D₀ at shape₂ W₂ F₂ CA att Wc hold ⊢
  have D₀m : D₀.m = s.1.extendWords [WordNode.empty] := by rw [← hD₀]; rfl
  have D₀stem : D₀.stem = stem := by rw [← hD₀]; rfl
  have D₀fringe : D₀.fringe = fringe := by rw [← hD₀]; rfl
  have Wg : WrittenData T M (T.tag3GatherState X M D₀ d rest s).1
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).hostIn
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).legs
      (T.stemPhysical M (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).root
        (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).stem
        (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).fringe)
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).old
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).root
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).stem
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).fringe := W₂
  have shape_u := T.tag3StateChord_shape entrance M M' (T.tag3GatherState X M D₀ d rest s)
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).hostIn
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).legs
    (T.stemPhysical M (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).root
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).stem
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).fringe)
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).old
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).root
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).stem
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).fringe shape₂ Wg d bg CA col' sh' step att
    ⟨(T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).rf, F₂.darts, F₂.olds, F₂.leaves, F₂.stems⟩
  -- the written counts
  have oldP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have oldP₂ : ∀ v ∈ (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).old, T.physNode v = false :=
    fun v hv => T.physNode_of_recordNode (shape₂.oldNodes v hv)
  have phys₀ := WrittenData.physNodeCount_eq T W oldP
  have phys₂ := WrittenData.physNodeCount_eq T Wg oldP₂
  have dec₀ := WrittenData.decoderNodeCount_eq T W oldP
  have dec₂ := WrittenData.decoderNodeCount_eq T Wg oldP₂
  have stG := T.tag3Gathered_stemTotal X M D₀ d s.freshBase s.1.1.length rest pDB qDB
  have lf₂ := T.tag3Gathered_leafTotal X M col sh D₀ d s.freshBase s.1.1.length rest pDB qDB (· + 2)
  have lf₁ := T.tag3Gathered_leafTotal X M col sh D₀ d s.freshBase s.1.1.length rest pDB qDB (fun _ => 1)
  rw [D₀stem] at stG
  rw [D₀fringe] at lf₂ lf₁
  have nB := length_blackDarts_le M
  have nV := length_vertexReps_le M
  -- the chord
  have decU := T.tag3WriteChord_decoders M (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).hostIn
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).root
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).legs
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).fringe d (sweepName s.freshBase 5 3)
    (sweepName s.freshBase 5 4) (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1 3)
    (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1 4)
    (T.tag3GatherIO X M D₀ d s.freshBase s.1.1.length rest)
    (T.tag3GatherInterior X M D₀ d s.freshBase s.1.1.length rest) (T.tag3GatherState X M D₀ d rest s).freshBase
    (T.tag3GatherState X M D₀ d rest s).1 (T.tag3GatherInterior_decNode X M D₀ d s.freshBase s.1.1.length rest)
  have physU := T.tag3WriteChord_phys M (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).hostIn
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).root
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).legs
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).fringe d (sweepName s.freshBase 5 3)
    (sweepName s.freshBase 5 4) (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1 3)
    (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1 4)
    (T.tag3GatherIO X M D₀ d s.freshBase s.1.1.length rest)
    (T.tag3GatherInterior X M D₀ d s.freshBase s.1.1.length rest) (T.tag3GatherState X M D₀ d rest s).freshBase
    (T.tag3GatherState X M D₀ d rest s).1
  obtain ⟨c₃, g₃⟩ := T.tag3WriteChord_grows M (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).hostIn
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).root
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).legs
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).fringe d (sweepName s.freshBase 5 3)
    (sweepName s.freshBase 5 4) (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1 3)
    (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1 4)
    (T.tag3GatherIO X M D₀ d s.freshBase s.1.1.length rest)
    (T.tag3GatherInterior X M D₀ d s.freshBase s.1.1.length rest) (T.tag3GatherState X M D₀ d rest s).freshBase
    (T.tag3GatherState X M D₀ d rest s).1
  have rU := recipeSum_chordOldAfter M (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).hostIn
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).root
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).fringe d (sweepName s.freshBase 5 3)
    (sweepName s.freshBase 5 4) (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1 3)
    (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1 4)
    (T.tag3GatherState X M D₀ d rest s).freshBase (T.tag3GatherState X M D₀ d rest s).1 CA.interior
  have rUs := Shape.recipeSum_eq T shape_u (T.recipeSum_chordPhysicalAfter M M'
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).root
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).stem
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).fringe _ _ _)
  have mU := shape_u.wellFormed.macroSize_eq
  -- the state after the move is the chord on the gathered state
  unfold tag3StateFrom
  simp only [tag3StateChord] at mU rUs ⊢
  -- the segment and the interior of the chord
  have segU := chordSeg_le col sh bg (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).fringe
    (T.tag3GatherState X M D₀ d rest s).freshBase
  have oU := T.tag3GatherInterior_length_le X M D₀ d s.freshBase s.1.1.length rest
  have ioU := T.tag3GatherIO_length_le X M D₀ d s.freshBase s.1.1.length rest pDB qDB
  rw [D₀stem] at ioU
  -- the growth of the drawing through the clearing and the gather
  have g₀ : Grows s.1 D₀.m 0 0 1 0 := by rw [D₀m]; exact Grows.extendWords _ _
  have g₁ := T.tag3ClearD_grows M col sh D₀ d s.freshBase s.1.1.length (M.vertexAfter (M.face (M.bigonQ d)))
    (M.vertexAfter (M.face (M.bigonP d))) pDB qDB pSB qSB (length_vertexAfter_le M _) (length_vertexAfter_le M _)
  rw [D₀stem, D₀fringe] at g₁
  have g₀₁ : Grows s.1 (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).m _ _ _ _ := g₀.trans g₁
  obtain ⟨c₂, g₂⟩ := T.tag3Gathered_grows X M D₀ d s.freshBase s.1.1.length rest
  have g₁₂ := g₀₁.trans g₂
  have g := g₁₂.trans g₃
  have mS := shape.wellFormed.macroSize_eq
  -- the interior of the chord against the cleared drawing
  have subO : (T.tag3Interior M D₀ d s.freshBase s.1.1.length).Subperm
      (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).old :=
    (List.sublist_append_left _ rest).subperm.trans hold.symm.subperm
  have subC : (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).old.Subperm
      (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).m.2.2 :=
    (List.sublist_append_right _ _).subperm.trans Wc.nodes.symm.subperm
  have pO : nodeSum (fun v => v.2.length) (T.tag3Interior M D₀ d s.freshBase s.1.1.length) ≤
      2 * (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).m.2.1.length := by
    have h₁ := ports_le_of_subperm (subO.trans subC)
    have h₃ := nodeSum_ports_eq (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).m.2.2
    have h₂ := Wc.wf.portList_length
    simp only [Macro.ribbonNames, List.length_map] at h₂
    exact h₁.trans (h₃.trans h₂).le
  have lO : (T.tag3Interior M D₀ d s.freshBase s.1.1.length).length ≤
      (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).m.2.2.length := (subO.trans subC).length_le
  have ioO := length_bigonIO_le (T.tag3Interior M D₀ d s.freshBase s.1.1.length) (sweepName s.freshBase 5 4)
    (T.tag3ClearedW M D₀ d s.freshBase s.1.1.length)
  have rC := g₀₁.ribbons
  have nC := g₀₁.nodes
  have rCg := g₀₁.recipes
  -- the recipes
  have rG := T.tag3Gathered_old_recipes X M D₀ d s.freshBase s.1.1.length rest
  have rC' := WrittenData.recipeSum_eq T Wc
  have rG' := WrittenData.recipeSum_eq T Wg
  have rHold : recipeSum (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).old =
      recipeSum (T.tag3Interior M D₀ d s.freshBase s.1.1.length) + recipeSum rest := by
    rw [recipeSum_perm hold, recipeSum_append]
  unfold diskCube at rG
  -- the bounds on the interior
  have inner : nodeSum (fun v => v.2.length) (T.tag3Interior M D₀ d s.freshBase s.1.1.length) +
      (T.tag3Interior M D₀ d s.freshBase s.1.1.length).length +
      (bigonIO (T.tag3Interior M D₀ d s.freshBase s.1.1.length) (sweepName s.freshBase 5 4)
        (T.tag3ClearedW M D₀ d s.freshBase s.1.1.length)).length + 3 ≤
      403 * (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + s.1.macroSize + 1) :=
    arith_inner pO lO ioO g₀₁.ribbons g₀₁.nodes mS phys₀
  have cube := cube_step (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + s.1.macroSize + 1)
    (nodeSum (fun v => v.2.length) (T.tag3Interior M D₀ d s.freshBase s.1.1.length) +
      (T.tag3Interior M D₀ d s.freshBase s.1.1.length).length +
      (bigonIO (T.tag3Interior M D₀ d s.freshBase s.1.1.length) (sweepName s.freshBase 5 4)
        (T.tag3ClearedW M D₀ d s.freshBase s.1.1.length)).length + 1)
      (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) _) inner)
  have sq := square_step X.vacLetters.length
    (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + s.1.macroSize + 1)
    (nodeSum (fun v => v.2.length) (T.tag3Interior M D₀ d s.freshBase s.1.1.length) +
      (T.tag3Interior M D₀ d s.freshBase s.1.1.length).length +
      (bigonIO (T.tag3Interior M D₀ d s.freshBase s.1.1.length) (sweepName s.freshBase 5 4)
        (T.tag3ClearedW M D₀ d s.freshBase s.1.1.length)).length + 3) inner
  have lsq := lin_le_square X.vacLetters.length
    (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + s.1.macroSize + 1) (Nat.le_add_left 1 _)
  have lcu := lin_le_cube (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + s.1.macroSize + 1)
    (Nat.le_add_left 1 _)
  have hIOlen : (T.tag3GatherIO X M D₀ d s.freshBase s.1.1.length rest).length =
      ((T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).1.stem (M.bigonQ d)).length := List.length_map _
  refine ⟨arith_dec decU dec₂ lf₁ dec₀, arith_phys physU phys₂ phys₀ stG lf₂ oU segU lf₁ dec₀ nB,
    arith_macro mU mS g.nodes g.ribbons oU segU lf₁ dec₀ ioU phys₀ nB,
    arith_ribbons g.ribbons segU lf₁ dec₀ ioU phys₀ nB,
    arith_words g.words sq lsq hIOlen ioU phys₀ nB (le_Z _ _ _ _),
    arith_recipes (rUs.trans rU) rG rHold rC' rCg cube lcu segU lf₁ dec₀ nB (le_Z' _ _ _ _)⟩

end ReplayTable

end SymPlGH.Record.Direct
