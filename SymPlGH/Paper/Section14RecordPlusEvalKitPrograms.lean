module

public import SymPlGH.Paper.Section14RecordPlusEvalKit
public import SymPlGH.Paper.Section14RecordPlusEvalPrograms
public import SymPlGH.Paper.Section14RecordPlusDecoProgramSides
public import SymPlGH.Paper.Section14RecordPlusEvalIslandPrinter

/-!
# The data of the evaluation of `D⁺` at the kit as programs (Section 14.10; Lemma 14.37)

At the kit the ports of the letters and of the bank wires are the addresses of the letters after the flattened program
(`kitLeafP`, `kitBankP`), the labels of the island cores of a side are constants of the side (`sideConstP`), and the
labels of the closures of the banks and the decoder coupons of the listed readouts are read in finite tables
(`tableLookupP`: `kitCloseLabelP` at the bank wires, `kitDecsP`, and `kitDecLP` at the listed readouts); the string
of a listed readout is the string of its readout wire (`kitDecZP`).
With the program of the trees of the strands of the detached trees (`detachedPP`) these are the programs of the data
of the evaluation (`kitEvalPrograms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run)

/-! ## The programs at the kit -/

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (CP : (plusCatalogue X B V).Programs)

/-- **The port of a letter at the kit**: its address after the flattened program. -/
def kitLeafP : Program (WordProgram × Letter) (ℕ × Bool) (prodBitEncoding programBits PB) PB :=
  portP (leafAddrP CP (projectFirst programBits PB) (projectSecond programBits PB)) false

theorem kitLeafP_run (ws : WordProgram) (a : Letter) :
    (kitLeafP X B V CP).run (ws, a) = (kitEvalData X B V).leafP ws a := by
  simp [kitLeafP, kitEvalData]

/-- **The port of the bank wire at the kit**: the port of the first letter of its string. -/
def kitBankP : Program (WordProgram × ℕ) (ℕ × Bool) (prodBitEncoding programBits NB) PB :=
  portP (leafAddrP CP (projectFirst programBits NB)
    (getDP (natProgram 0) (CP.wl.comp (portP (projectSecond programBits NB) false)) (0, false))) false

theorem kitBankP_run (ws : WordProgram) (b : ℕ) :
    (kitBankP X B V CP).run (ws, b) = (kitEvalData X B V).bankP ws b := by
  simp only [kitBankP, portP_run, leafAddrP_run, projectFirst_run, getDP_run, natProgram_run, Program.comp_run,
    CP.wl_run, projectSecond_run, kitEvalData]
  congr 3
  rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?]
  rfl

local notation "𝕋" => routeTable X (routeTyping X)
local notation "κR" => routeKeyData X (routeTyping X)

/-- **The label of the closure of a bank wire at the kit**, read in the table of the banks of the side. -/
def kitCloseLabelP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB :=
  ifProgram (projectFirst BB NB)
    (tableLookupP ((V.banks true).map fun b => (b, kitCloseLabel X B V true b)) 0 (projectSecond BB NB))
    (tableLookupP ((V.banks false).map fun b => (b, kitCloseLabel X B V false b)) 0 (projectSecond BB NB))

theorem kitCloseLabelP_run (s : Bool) {b : ℕ} (hb : b ∈ V.banks s) :
    (kitCloseLabelP X B V).run (s, b) = (kitEvalData X B V).labCl s b := by
  cases s <;>
    simp only [kitCloseLabelP, ifProgram_run, projectFirst_run, Bool.false_eq_true, ↓reduceIte, tableLookupP_run,
      projectSecond_run] <;>
    exact getD_flatMap_table_of_mem _ _ _ hb

/-- The table of the occurrences on the empty word of a list of keys, at their labels. -/
def occTable {β : Type} (f : CouponKey → Option β) (ks : List CouponKey) : List (ℕ × Option β) :=
  ks.flatMap fun k => match k with
    | .occ l u _ => if u = [] then [(l, f k)] else []
    | _ => []

theorem occTable_lookup {β : Type} (f : CouponKey → Option β) (l : ℕ) : ∀ ks : List CouponKey,
    ((occTable f ks).flatMap fun p => if p.1 = l then [p.2] else []).getD 0 none =
      (ks.find? fun k => match k with
        | .occ l' u _ => decide (l' = l ∧ u = [])
        | _ => false).bind f
  | [] => rfl
  | k :: ks => by
      have ih := occTable_lookup f l ks
      cases k with
      | occ l' u v =>
          simp only [occTable, List.flatMap_cons, List.find?_cons] at ih ⊢
          by_cases hu : u = []
          · by_cases hl : l' = l
            · subst hu hl; simp
            · simp only [hu, ↓reduceIte, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, hl,
                List.nil_append, List.append_nil, and_true, decide_false]
              exact ih
          · simp only [hu, ↓reduceIte, List.flatMap_nil, List.nil_append, and_false, decide_false]
            exact ih
      | _ => simpa [occTable, List.find?_cons] using ih

/-- The table of the decoder coupons of the listed readouts at the kit: the number of the coupon of every key of an
occurrence on the empty word, at its label. -/
def kitDecTable : List (ℕ × Option ℕ) :=
  occTable (fun k => (oldAt X (routeTyping X) (kitExtra X B V) k ((κR).words (T := 𝕋) k).1
    ((κR).words (T := 𝕋) k).2).map Fin.val) ((κR).keys (T := 𝕋))

theorem kitDecTable_lookup (l : ℕ) :
    ((kitDecTable X B V).flatMap fun p => if p.1 = l then [p.2] else []).getD 0 none = (kitDec X B V l).map Fin.val := by
  rw [kitDecTable, occTable_lookup, kitDec, kitDecKey]
  cases (List.find? _ _) <;> rfl

/-- **The decoder coupons of the listed readouts at the kit**, read in the table. -/
def kitDecsP : Program (Bool × ℕ) (Option ℕ) (prodBitEncoding BB NB) (optionBitEncoding NB) :=
  tableLookupP (kitDecTable X B V) none (projectSecond BB NB)

theorem kitDecsP_run (s : Bool) (l : ℕ) :
    (kitDecsP X B V).run (s, l) = ((kitEvalData X B V).decs s l).map Fin.val := by
  rw [kitDecsP, tableLookupP_run, projectSecond_run]
  exact kitDecTable_lookup X B V l

/-- **The label of a listed readout at the kit**, read in the table of the decoders of the side. -/
def kitDecLP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB :=
  ifProgram (projectFirst BB NB)
    (tableLookupP ((B.decs true).map fun k => (k, B.label true k)) 0 (projectSecond BB NB))
    (tableLookupP ((B.decs false).map fun k => (k, B.label false k)) 0 (projectSecond BB NB))

theorem kitDecLP_run (s : Bool) {k : ℕ} (hk : k ∈ B.decs s) :
    (kitDecLP X B).run (s, k) = (kitEvalData X B V).decL s k := by
  cases s <;>
    simp only [kitDecLP, ifProgram_run, projectFirst_run, Bool.false_eq_true, ↓reduceIte, tableLookupP_run,
      projectSecond_run] <;>
    exact getD_flatMap_table_of_mem _ _ _ hk

/-- **The string of a listed readout at the kit**: the string of its readout wire. -/
def kitDecZP : Program (Bool × ℕ) Word (prodBitEncoding BB NB) WB := CP.wl.comp CP.readoutWire

theorem kitDecZP_run (s : Bool) (k : ℕ) : (kitDecZP X B V CP).run (s, k) = (kitEvalData X B V).decZ s k := by
  simp only [kitDecZP, Program.comp_run, CP.readoutWire_run, CP.wl_run]
  rfl

/-- **The strings of the listed readouts of every record are read at the kit.** -/
theorem kit_decZReads (K : RecordKit) (r : Record) :
    DecZReads (Cat := plusCatalogue X B V) (Ev := kitEvalData X B V) (K := K) (kitDecZP X B V CP) r :=
  fun _ _ _ m _ _ k _ => kitDecZP_run X B V CP (plusCatalogue X B V |>.side m) k

/-- **The programs of the data of the evaluation at the kit.** -/
def kitEvalPrograms : EvalData.Programs (kitEvalData X B V) where
  gt := (plusCatalogue X B V).detachedPP CP
  gt_run s t ws := (plusCatalogue X B V).detachedPP_run CP s t ws
  leafP := kitLeafP X B V CP
  leafP_run := kitLeafP_run X B V CP
  bankP := kitBankP X B V CP
  bankP_run := kitBankP_run X B V CP
  labCu := sideConstP (fun s => (kitEvalData X B V).labCu s) (Program.identity BB)
  labCu_run s := by simp
  labDp := sideConstP (fun s => (kitEvalData X B V).labDp s) (Program.identity BB)
  labDp_run s := by simp
  labSl := sideConstP (fun s => (kitEvalData X B V).labSl s) (Program.identity BB)
  labSl_run s := by simp
  labDl := sideConstP (fun s => (kitEvalData X B V).labDl s) (Program.identity BB)
  labDl_run s := by simp
  decs := kitDecsP X B V
  decs_run := kitDecsP_run X B V

/-- **The reads of the island core of a covered detached node at the kit**: the label of the closure at its bank wire
and, at the listed readouts of the side, their labels and strings. -/
theorem kit_islandReads (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (ws : WordProgram) (t : RTree) (w : ℕ)
    (hcov : (plusCatalogue X B V).NodeCovered ws K (.detached t w))
    (hdec : ∀ m, (K.detached t ws w).src = [m] →
      ∀ k ∈ ((plusCatalogue X B V).detachedP ws t).decs, k ∈ B.decs ((plusCatalogue X B V).side m)) :
    IslandReads (Cat := plusCatalogue X B V) (Ev := kitEvalData X B V) (K := K) (kitDecZP X B V CP)
      (kitDecLP X B) (kitCloseLabelP X B V) ws t w := by
  intro m hm
  obtain ⟨m', hm', hinc, -⟩ := hcov
  rw [hm] at hm'
  obtain rfl : m = m' := List.singleton_injective hm'
  obtain ⟨b, mb⟩ := m
  have hmb : mb = false := hK t ws w (b, mb) hm
  subst hmb
  have hbank : b ∈ V.banks ((plusCatalogue X B V).side (b, false)) := by
    by_contra hb
    obtain ⟨kk, hk⟩ := Option.isSome_iff_exists.mp hinc
    have h0 : (if b ∈ V.banks ((plusCatalogue X B V).side (b, false)) then
        keyAt X (routeTyping X) (kitExtra X B V) (closureKey X B V ((plusCatalogue X B V).side (b, false)) b false)
          (flatLetter B.wl (b, false)) [colourAt X (routeTyping X) ((plusCatalogue X B V).side (b, false)) true,
            kitColour X ((plusCatalogue X B V).side (b, false))] else none) = some kk := hk
    rw [if_neg hb] at h0
    cases h0
  refine ⟨kitCloseLabelP_run X B V _ hbank, fun k hk => ⟨kitDecLP_run X B V _ (hdec _ hm k hk), kitDecZP_run X B V CP _ k⟩⟩

end Kit

end SymPlGH.Paper.Section14Record
