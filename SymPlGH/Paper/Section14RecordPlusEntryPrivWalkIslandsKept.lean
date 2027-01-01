module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsWords
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryHPAt
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryInstances

/-!
# The island test and the kept table of the island data of `D⁺` at the kit (Section 14.10)

The island test of the private walk of `D⁺` is the island test at the closure labels of the route (`isIslandC`), read
on the tokens of a subterm by a program (`plusIslandTokP_tokens`); a leaf is no island core (`isIslandC_leaf`). For
island data `D` of `D⁺` on the table `plusIslandTableI` with the leaf labels and the leaf words of the kit, the table
with the kept leaves agrees with the table at every table node whose leaf output lies on the words of the leaves
(`plusKept_eq`, `plusKept_tablesAll`), the permutations of the ports read over the kept expansion are those of the
expansions (`plusKept_inPC`, `plusKept_outPC`), and a leaf expanding over the kept table carries the top label `1`
when the leaves over the whole table do (`plusKept_top`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
  SymPlGH.Complexity SymPlGH.Complexity.Structured

/-! ## The island test -/

section Test

variable {L₀ : PlanarCounting.Statement.ExactFieldPresentation} {n : ℕ} {S : CouponSignature n}

/-- **A leaf is no island core**: the island test holds only at composites. -/
theorem isIslandC_leaf (closeL : ℕ → Bool) : ∀ s : CExpr S, IsLeafC s → isIslandC closeL s = false := by
  intro s hs
  cases s <;> first | rfl | exact False.elim hs

end Test

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

/-- **The island test of the private walk of `D⁺` on the tokens of a subterm**: a composite whose first arm is a table
entry at a closure label of the cores of the route. -/
abbrev plusIslandTokP : Program (List CToken) Bool (listBitEncoding ctokenBits) CompileProg.BB :=
  EvenProg.islandTokProgram (textLabelCode (plusRD X 𝐑 𝐱)) (coreCloseLP (coreList (𝕋) (𝕋).islandLabel))

/-- **The island test of the private walk of `D⁺` reads its island cores** on the tokens of every subterm. -/
theorem plusIslandTokP_tokens (s : CExpr (plusRD X 𝐑 𝐱).signature) :
    (plusIslandTokP X B V).run s.tokens = isIslandC (coreCloseL (𝐤)) s :=
  EvenProg.islandTokProgram_tokens (textLabelCode (plusRD X 𝐑 𝐱)) (coreCloseLP _) (coreCloseLP_run _) s

variable {laws : (plusTDatum X 𝐑 𝐱).Laws}
  {Bw : Equiv.Perm (ClassVariant D DL DR C) → Matrix (plusTDatum X 𝐑 𝐱).Reg (plusTDatum X 𝐑 𝐱).Reg
    (routeLetters X).K.K}
  {M : MoritaLines (plusTDatum X 𝐑 𝐱) laws} {rail : Letter → Bool} {Tr : ReplayTable (routeLetters X).K.K}
  {NT : NodeTables (plusRD X 𝐑 𝐱).signature} {states : Set MacroState}
  (Dp : RouteIslandC (plusCore X 𝐑 𝐱) (plusTD X 𝐑 𝐱) 𝐟 𝐜 (routePerm X) laws Bw M rail (plusIslandTableI X B V) Tr NT
    states)

/-- **The kept table agrees with the table where the leaf output lies on the words of the leaves.** -/
theorem plusKept_eq (hleafL : Dp.leafL = coreLeafL (𝐤)) (hZs : Dp.Zs = plusIslandI_Zs X B) {l : ℕ} {us vs : Word}
    (h : coreLeafL (𝐤) l = true → vs ∈ plusIslandI_Zs X B) :
    Dp.keptTable l us vs = plusIslandTableI X B V l us vs := by
  unfold RouteIslandC.keptTable
  rw [hleafL, hZs]
  split_ifs
  rfl

/-- **The kept table agrees with the table at every table node of an expression whose leaf outputs lie on the words of
the leaves.** -/
theorem plusKept_tablesAll (hleafL : Dp.leafL = coreLeafL (𝐤)) (hZs : Dp.Zs = plusIslandI_Zs X B) (ws : WordProgram)
    (c : CExpr (plusRD X 𝐑 𝐱).signature)
    (h : c.TablesAll fun l _ t => coreLeafL (𝐤) l = true → portWordAt ws t ∈ plusIslandI_Zs X B) :
    c.TablesAll fun l s t => Dp.keptTable l (portWordAt ws s) (portWordAt ws t) =
      plusIslandTableI X B V l (portWordAt ws s) (portWordAt ws t) :=
  tablesAll_imp (fun _ _ _ hl => plusKept_eq X B V Dp hleafL hZs hl) c h

variable (railT : Letter → Bool) {H : Type} [Group H] (Tl : LiftedLetters (plusTDatum X 𝐑 𝐱) (plusRD X 𝐑 𝐱).letters H)
  (ws : WordProgram)

/-- **The permutations of the input words read over the expansion are those of the expansions over the kept table.** -/
theorem plusKept_inPC : ∀ (c : CExpr (plusRD X 𝐑 𝐱).signature) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v}
    {ps : List ℕ}, CExpr.expandVars ((plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 railT Dp.keptTable) ws c = some (E, ps) →
      EvenProg.inPC Tl ((plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 railT (plusIslandTableI X B V)) ws c =
        wordPerm Tl.σ E.1 := fun c _ _ hE =>
  (congrFun (inPC_congr ws Tl (X := (plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 railT (plusIslandTableI X B V))
    (X' := (plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 railT Dp.keptTable) rfl) c).trans
    (inPC_eq_wordPerm Tl ((plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 railT Dp.keptTable) ws c hE)

/-- **The permutations of the output words read over the expansion are those of the expansions over the kept
table.** -/
theorem plusKept_outPC : ∀ (c : CExpr (plusRD X 𝐑 𝐱).signature) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v}
    {ps : List ℕ}, CExpr.expandVars ((plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 railT Dp.keptTable) ws c = some (E, ps) →
      EvenProg.outPC Tl ((plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 railT (plusIslandTableI X B V)) ws c =
        wordPerm Tl.σ E.2.1 := fun c _ _ hE =>
  (congrFun (outPC_congr ws Tl (X := (plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 railT (plusIslandTableI X B V))
    (X' := (plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 railT Dp.keptTable) rfl) c).trans
    (outPC_eq_wordPerm Tl ((plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 railT Dp.keptTable) ws c hE)

/-- **A leaf expanding over the kept table carries the top label `1`** when every leaf other than an occurrence does
over the whole table. -/
theorem plusKept_top (P : ∀ {u v : List (Fin (plusRD X 𝐑 𝐱).letters)},
      OExpr (plusRD X 𝐑 𝐱).signature u v → Prop)
    (htop : ∀ c : CExpr (plusRD X 𝐑 𝐱).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ},
      CExpr.expandVars ((plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 railT (plusIslandTableI X B V)) ws c = some (E, ps) →
        P E.2.2) :
    ∀ c : CExpr (plusRD X 𝐑 𝐱).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ},
      CExpr.expandVars ((plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 railT Dp.keptTable) ws c = some (E, ps) → P E.2.2 :=
  fun c hc hne _ _ hE => htop c hc hne (Dp.expandVars_kept_leaf railT ws c hc hE)

end Kit

end SymPlGH.Paper.Section14Record
