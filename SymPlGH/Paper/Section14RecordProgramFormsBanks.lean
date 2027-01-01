module

public import SymPlGH.Paper.Section14RecordProgramFormsChain

/-!
# The bank wires of the entrance read off its trees of steps (proof of Lemma 14.21)

The bank wires of the contents of the faces of `D₀` (`entranceBanks`) are listed in the order of the steps: the wires
of every box, of every rotated form and of every gathered form (`FTree.trace`). So they are read off the trees of
steps of the faces (`entranceBanks_eq`), and the further pairs of a face list theirs in closed form
(`traceChain_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Complexity.TM2ThreadedListFold

section Trace

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (wd : ℕ → Word)

/-- **The bank wires of a content**, in the order of its steps. -/
def FTree.trace : FTree → List ℕ
  | .box R L _ _ _ => wiresOf (R, L)
  | .cup _ => []
  | .rot a p k => a.trace ++ wiresOf ((FTree.rot a p k).wires ops wd)
  | .juxt a b => a.trace ++ b.trace ++ wiresOf (gatherPair ops (a.wires ops wd) (b.wires ops wd))
  | .close a _ _ => a.trace
  | .scalar _ a => a.trace

/-- The bank wires of the further pairs of a face, juxtaposed with a content of wires `W`. -/
def traceChain : Option ℕ × Option ℕ → List FTree → List ℕ
  | _, [] => []
  | W, u :: us => u.trace ops wd ++ wiresOf (gatherPair ops W (u.wires ops wd)) ++
      traceChain (gatherPair ops W (u.wires ops wd)) us

theorem juxtsF_trace : ∀ (us : List FTree) (t : FTree),
    (juxtsF us t).trace ops wd = t.trace ops wd ++ traceChain ops wd (t.wires ops wd) us
  | [], t => by simp [juxtsF, traceChain]
  | u :: us, t => by
      rw [juxtsF, juxtsF_trace us]
      simp only [FTree.trace, FTree.wires, traceChain, List.append_assoc]

theorem scalarsF_trace : ∀ (cs : List ℕ) (t : FTree), (scalarsF cs t).trace ops wd = t.trace ops wd
  | [], t => rfl
  | c :: cs, t => by
      have := scalarsF_trace cs (.scalar c t)
      unfold scalarsF at this ⊢
      rw [List.foldl_cons, this]
      rfl

/-- **The chain of bank wires in closed form.** -/
theorem traceChain_eq : ∀ (W : Option ℕ × Option ℕ) (us : List FTree), traceChain ops wd W us =
    ((List.range us.length).map fun k =>
      let Wk := stateAfter (fun p => gatherPair ops p.1 p.2) W ((us.take k).map fun u => u.wires ops wd)
      let u := us.getD k (.cup 0)
      u.trace ops wd ++ wiresOf (gatherPair ops Wk (u.wires ops wd))).flatten
  | W, [] => by simp [traceChain]
  | W, u :: us => by
      rw [traceChain, traceChain_eq _ us, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.flatten_cons, List.map_map]
      simp only [List.take_zero, List.map_nil, stateAfter_nil, List.getD_cons_zero, Function.comp_def,
        List.take_succ_cons, List.map_cons, List.getD_cons_succ, List.append_assoc]
      rfl

end Trace

/-! ## The bank wires of the entrance -/

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData)

theorem sectorW_eq (s : Bool) (key m o k : ℕ) :
    sectorW C x wt ops B s key m o k = ((sectorF C B s key m o k).trace ops (entranceAt C x wt).program.word,
      (sectorF C B s key m o k).wires ops (entranceAt C x wt).program.word) := by
  unfold sectorW sectorF
  split_ifs <;> simp [FTree.trace, FTree.wires, rotW, gatherW, gatherPair, List.append_assoc]

theorem dartW_eq (d : Fin (board D x).dartCount) :
    dartW C x wt ops B d = ((dartF C x wt B d).trace ops (entranceAt C x wt).program.word,
      (dartF C x wt B d).wires ops (entranceAt C x wt).program.word) :=
  sectorW_eq C x wt ops B _ _ _ _ _

theorem pairBankW_eq (dR dL : Fin (board D x).dartCount) :
    pairBankW C x wt ops B dR dL = ((pairF C x wt B dR dL).trace ops (entranceAt C x wt).program.word,
      (pairF C x wt B dR dL).wires ops (entranceAt C x wt).program.word) := by
  simp only [pairBankW, dartW_eq, pairF, pairFN, FTree.trace, FTree.wires, rotW, gatherW, gatherPair,
    List.append_assoc]

theorem pairsRestW_eq : ∀ (l : List (Fin (board D x).dartCount)) (W : Option ℕ × Option ℕ),
    (pairsRestW C x wt ops B l W).1 = traceChain ops (entranceAt C x wt).program.word W (pairsFs C x wt B l)
  | dR :: dL :: l, W => by
      rw [pairsRestW, pairsFs, traceChain, pairsRestW_eq l, pairBankW_eq]
      simp only [gatherW, gatherPair, List.append_assoc]
  | [], W => by simp [pairsRestW, pairsFs, traceChain]
  | [_], W => by simp [pairsRestW, pairsFs, traceChain]

theorem pairsRestW_snd : ∀ (l : List (Fin (board D x).dartCount)) (W : Option ℕ × Option ℕ),
    (pairsRestW C x wt ops B l W).2 = stateAfter (fun p => gatherPair ops p.1 p.2) W
      ((pairsFs C x wt B l).map fun u => u.wires ops (entranceAt C x wt).program.word)
  | dR :: dL :: l, W => by
      rw [pairsRestW, pairsFs, pairsRestW_snd l, pairBankW_eq]
      simp [gatherW, gatherPair, stateAfter]
  | [], W => by simp [pairsRestW, pairsFs]
  | [_], W => by simp [pairsRestW, pairsFs]

theorem faceW_eq (d : Fin (board D x).dartCount) :
    (faceW C x wt ops B d).1 = (faceF C x wt B d).trace ops (entranceAt C x wt).program.word := by
  unfold faceW faceF
  split
  · next dR dL l h =>
      rw [h, pairsFs, pairsRestW_eq, pairBankW_eq, juxtsF_trace]
  · next h =>
      have : pairsFs C x wt B (faceWalk x d).reverse = [] := by
        match hw : (faceWalk x d).reverse with
        | dR :: dL :: l => exact absurd hw (h dR dL l)
        | [] => rfl
        | [_] => rfl
      rw [this]
      rfl

/-- **The bank wires of the entrance read off the trees of steps of its faces.** -/
theorem entranceBanks_eq : entranceBanks C x wt ops B =
    ((faceStarts x).map fun d => (faceF C x wt B d).trace ops (entranceAt C x wt).program.word).flatten := by
  unfold entranceBanks
  induction faceStarts x with
  | nil => rfl
  | cons d ds ih => rw [facesW, ih, faceW_eq]; rfl

end Instance

end SymPlGH.Paper.Section14Record
