module

public import SymPlGH.Decision.Compile.Bal.OddCol.SizeLay
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeIdsComp
public import SymPlGH.Decision.Compile.Bal.WithMEPrimrec
public import SymPlGH.Decision.Bounded.ExtBound
public import SymPlGH.Decision.Bounded.Fill
public import SymPlGH.Decision.Loops.Retained

/-!
# The size of the extension of a skeleton by the column table and a graded table

See Section 44. The entries of the appended slots of a completion and its listed
identities (`exSup`) are computed from the skeleton and data of a code type (`oddExtT`): the entries themselves, the
grading part, the codes of the column table (`colDataOf`), the cyclic datum, the first decoding slot and the number
of decoding slots (`oddExtΦ`, `oddExtΦ_eq`). This computation is computable (`oddExtΦ_computable`), so the size of
the extension is at most the enumeration bound `oddExtB` at the index bound of the skeleton, the literal bound of
the declared slots and a bound on the size of the data (`extNorm_le_oddExtB`); the bound is computable
(`oddExtB_computable`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### The data and the extension -/

/-- The code type of the codes of a column table (`ColData`). -/
abbrev colDataT : Ty := .prod .nat (.prod .nat (.prod (.list (.list .nat)) (.prod .nat (.list (.list .nat)))))

example : colDataT.denote = ColData := rfl

/-- **The code type of the data of the extension**: the entries of the appended slots, the grading part, the codes of
the column table, the cyclic datum, the first decoding slot and the number of decoding slots. -/
abbrev oddExtT : Ty :=
  .prod (.list Bal.Prog.slotT) (.prod gPartT (.prod colDataT (.prod OddPal.Prog.cycT (.prod .nat .nat))))

/-- **The extension of a skeleton from data**: the entries of the appended slots and the listed identities of the
completion, with the layout of the column part computed from the codes of the column table. -/
def oddExtΦ (s₀ : Shape) (y : oddExtT.denote) :
    List (ℕ × ℕ × Option (List (List NumC))) × List (List MTok × List MTok) :=
  (y.1, exSup s₀ (s₀.withME (s₀.mats ++ y.1) []).fillUniv y.2.1
    (colLayC (s₀.withOuter (GPart.outer y.2.1)) s₀.mats.length s₀.kdim y.2.2.2.1 y.2.2.1) y.2.2.2.1 y.2.2.2.2.1
    y.2.2.2.2.2)

/-- The size of an odd extension is the sum of the sizes of its components. -/
theorem tyNorm_oddExtT (y : oddExtT.denote) : tyNorm oddExtT y = tyNorm (.list Bal.Prog.slotT) y.1 +
    (tyNorm gPartT y.2.1 + (tyNorm colDataT y.2.2.1 + (tyNorm OddPal.Prog.cycT y.2.2.2.1 +
      (y.2.2.2.2.1 + y.2.2.2.2.2)))) := rfl

/-- **The extension from data is computable** in the skeleton and the data. -/
theorem oddExtΦ_computable : Computable fun p : Shape × oddExtT.denote => oddExtΦ p.1 p.2 := by
  have hs : Computable fun p : Shape × oddExtT.denote => p.1 := Computable.fst
  have ht : Computable fun p : Shape × oddExtT.denote => p.2.1 := Computable.fst.comp Computable.snd
  have hg : Computable fun p : Shape × oddExtT.denote => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hcd : Computable fun p : Shape × oddExtT.denote => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hc : Computable fun p : Shape × oddExtT.denote => p.2.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hb : Computable fun p : Shape × oddExtT.denote => p.2.2.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      Computable.snd))))
  have hn : Computable fun p : Shape × oddExtT.denote => p.2.2.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      Computable.snd))))
  have hS := Shape.fillUniv_computable.comp (Shape.withME_primrec.to_comp.comp (Computable.pair hs (Computable.pair
    (Computable.list_append.comp (Shape.mats_primrec.to_comp.comp hs) ht)
      (Computable.const ([] : List (List MTok × List MTok))))))
  have hlay := colLayC_computable.comp (Computable.pair (withOuter_primrec.to_comp.comp hs
    (GPart.outer_primrec.to_comp.comp hg)) (Computable.pair (Computable.list_length.comp
      (Shape.mats_primrec.to_comp.comp hs)) (Computable.pair (Shape.kdim_primrec.to_comp.comp hs)
        (Computable.pair hc hcd))))
  have hx := exSup_computable.comp (Computable.pair (Computable.pair hs hS) (Computable.pair (Computable.pair hg hlay)
    (Computable.pair hc (Computable.pair hb hn))))
  exact (Computable.pair ht hx).of_eq fun _ => rfl

/-- **The enumeration bound of the extension** at the index bound `B` of the skeleton, the literal bound `LL` of the
declared slots and the bound `nD` on the size of the data. -/
def oddExtB (B LL nD : ℕ) : ℕ := extBound oddExtT oddExtΦ B LL nD

/-- `oddExtB` is computable as a function of the tuple of its arguments. -/
theorem oddExtB_computable : Computable fun x : ℕ × ℕ × ℕ => oddExtB x.1 x.2.1 x.2.2 := by
  have hΦ : Computable fun p : (ℕ × ℕ × ℕ) × Shape × oddExtT.denote => oddExtΦ p.2.1 p.2.2 :=
    oddExtΦ_computable.comp Computable.snd
  exact extBound_computable oddExtT (Φ := fun _ : ℕ × ℕ × ℕ => oddExtΦ) hΦ Computable.fst
    (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

/-! ### The size of the codes of a column table -/

section ColData

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
  {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota)

/-- The terms of a listed row read listed columns. -/
theorem FlatTab.rowT_lt {dd : RowD} (hdd : dd ∈ T.rows) {j : ℕ} (hj : j < T.M) :
    (T.rowT dd j).2 < T.cols.length := by
  rcases mem_rowDs hdd with rfl | ⟨a, b, ha, hb, rfl⟩ | ⟨y, a, ha, rfl⟩ | ⟨l, -, rfl⟩
  · exact (T.empty_typed j hj).1
  · exact (T.join_typed a ha b hb j hj).1
  · exact (T.bend_typed y a ha j hj).1
  · exact (T.leaf_typed _ j hj).1

/-- **The size bound of the codes of a column table** with carrier codes at most `cl`, at most `nc` columns of at
most `U` codes, `M` terms per row and `nL` leaf rows. -/
def colDataB (cl nc U M nL : ℕ) : ℕ :=
  cl + (cl + (nc * (U * (cl + 1) + 1) + (M + (1 + nc * nc + 2 * nc + nL) * (M * (nc + 1) + 1))))

/-- The size of the column data of a table is within the column data bound. -/
theorem tyNorm_colDataOf_le {cl nc U M nL : ℕ} (hc_l : ∀ b, cL b ≤ cl) (hnc : T.cols.length ≤ nc)
    (hU : ∀ a ∈ T.cols, a.1.length ≤ U ∧ ∀ c ∈ a.1, c ≤ cl) (hM : T.M ≤ M) (hnL : (oddLeafD cc).length ≤ nL) :
    tyNorm colDataT (colDataOf T) ≤ colDataB cl nc U M nL := by
  have h1 : tyNorm (.list (.list .nat)) (T.cols.map Prod.fst) ≤ nc * (U * (cl + 1) + 1) := by
    refine (Loops.tyNorm_list_le (a := .list .nat) _ (U * (cl + 1)) fun l hl => ?_).trans ?_
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
      exact (Loops.tyNorm_list_le (a := .nat) a.1 cl fun c hc => (hU a ha).2 c hc).trans
        (Nat.mul_le_mul_right _ (hU a ha).1)
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ hnc
  have h2 : tyNorm (.list (.list .nat)) (T.rows.map fun dd => (List.range T.M).map fun j => (T.rowT dd j).2) ≤
      (1 + nc * nc + 2 * nc + nL) * (M * (nc + 1) + 1) := by
    refine (Loops.tyNorm_list_le (a := .list .nat) _ (M * (nc + 1)) fun l hl => ?_).trans ?_
    · obtain ⟨dd, hdd, rfl⟩ := List.mem_map.1 hl
      refine (Loops.tyNorm_list_le (a := .nat) _ nc fun v hv => ?_).trans ?_
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
        exact ((T.rowT_lt hdd (List.mem_range.1 hj)).trans_le hnc).le
      · rw [List.length_map, List.length_range]
        exact Nat.mul_le_mul_right _ hM
    · rw [List.length_map, FlatTab.rows, length_rowDs]
      have := Nat.mul_le_mul hnc hnc
      exact Nat.mul_le_mul_right _ (by omega)
  have e : tyNorm colDataT (colDataOf T) = cL false + (cL true + (tyNorm (.list (.list .nat)) (T.cols.map Prod.fst) +
      (T.M + tyNorm (.list (.list .nat)) (T.rows.map fun dd => (List.range T.M).map fun j => (T.rowT dd j).2)))) :=
    rfl
  rw [e]
  have := hc_l false
  have := hc_l true
  unfold colDataB
  omega

end ColData

/-! ### The extension of a completion -/

section Completion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (s₀ : Shape) (A₀ : ℕ → FM)
  (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀)

local notation "GP" => GradTab.gpartOf T hz F.k N₀ []
local notation "TL" => tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "LAY" => colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀
local notation "CP" => colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀
local notation "DP" => decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "CT" => CarrierLetters.flatTab RT
  (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl) hk

/-- **The extension of a completion is computed from its data** by `oddExtΦ`: the entries of the appended slots, the
grading part, the codes of the column table, the cyclic datum, the first decoding slot and the number of decoding
slots give the entries and the listed identities of the completion. -/
theorem oddExtΦ_eq : oddExtΦ s₀ ((TL).map DSlot.entry, GP, colDataOf (CT), I.cc, s₀.mats.length + (CP).length,
    (DP).length) = ((TL).map DSlot.entry,
      exSup s₀ (s₀.extend (TL) []).fillUniv (GP) (LAY) I.cc (s₀.mats.length + (CP).length) (DP).length) := by
  refine Prod.ext rfl ?_
  show exSup _ _ _ (colLayC (s₀.withOuter (GP).outer) s₀.mats.length s₀.kdim I.cc (colDataOf (CT))) _ _ _ = _
  exact congrArg (fun y => exSup s₀ (s₀.extend (TL) []).fillUniv (GP) y I.cc (s₀.mats.length + (CP).length)
    (DP).length) (colLay_eq (CT) _ _ _).symm

/-- **The size of the extension of a completion** (the entries of its appended slots and its further identities) is
at most the enumeration bound `oddExtB` at the index bound of the skeleton, the literal bound `LL` of the declared
slots and the sum of bounds on the sizes of the entries, of the grading part and of the codes of the column table,
the size of the cyclic datum and the slot number `N₀`. -/
theorem extNorm_le_oddExtB {dd LL nTL nGP nCD : ℕ} (hW : ∀ h ∈ oddDecl I.cc I.iota, h.Within dd LL)
    (hTL : tyNorm (.list Bal.Prog.slotT) ((TL).map DSlot.entry) ≤ nTL) (hGP : tyNorm gPartT (GP) ≤ nGP)
    (hCD : tyNorm colDataT (colDataOf (CT)) ≤ nCD) (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) :
    tyNorm (.list Bal.Prog.slotT) ((TL).map DSlot.entry) +
        tyNorm (.list Bal.Prog.extraT) (exOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) ≤
      oddExtB (bnd prm.skel) LL (nTL + nGP + nCD + tyNorm OddPal.Prog.cycT I.cc + N₀) := by
  have h1 := tyNorm_le_of_sublist Bal.Prog.extraT
    (exOf_sublist Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)
  have hx : tyNorm oddExtT ((TL).map DSlot.entry, GP, colDataOf (CT), I.cc, s₀.mats.length + (CP).length,
      (DP).length) ≤ nTL + nGP + nCD + tyNorm OddPal.Prog.cycT I.cc + N₀ := by
    rw [tyNorm_oddExtT]
    dsimp only
    rw [List.length_append] at hN
    omega
  have h2 := extSize_le_extBound oddExtT oddExtΦ (hF.within hW) hx
  rw [oddExtΦ_eq] at h2
  exact (Nat.add_le_add_left h1 _).trans h2

/-- **The size of the codes of the column table**: carrier codes at most `nT + 2`, at most `nc` columns of at most
`U` codes, `M` terms per row and `nL` leaf rows. -/
theorem tyNorm_colData_CT_le {nc U M nL : ℕ} (hnc : (CT).cols.length ≤ nc)
    (hU : ∀ a ∈ (CT).cols, a.1.length ≤ U) (hM : I.m + 1 ≤ M) (hnL : (oddLeafD I.cc).length ≤ nL) :
    tyNorm colDataT (colDataOf (CT)) ≤ colDataB ((bimDims (tcSymReal Od G₀ e) R D z).length + 2) nc U M nL := by
  refine tyNorm_colDataOf_le (CT) (fun b => ?_) hnc (fun a ha => ⟨hU a ha, fun c hc => ?_⟩) hM hnL
  · rw [ofOuter_cL]
    cases b <;> simp
  · rcases CarrierLetters.col_mem RT _ ha with h | ⟨r, -, h⟩
    · rw [h] at hc
      cases hc
    · rw [h] at hc
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc
      show List.length (bimDims (tcSymReal Od G₀ e) R D z) + (if b then 1 else 0) + 1 ≤ _
      cases b <;> simp

end Completion

end SymPlGH.Decision.Compile.Bal.OddCol
