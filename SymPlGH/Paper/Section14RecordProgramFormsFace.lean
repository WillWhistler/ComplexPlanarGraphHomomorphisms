module

public import SymPlGH.Paper.Section14RecordProgramFormsJuxts

/-!
# The content of a face with its form, by a machine (proof of Lemma 14.21)

From the tables, the content of the face of a dart with its form is the juxtaposition of its pairs of sectors against
the walk (`tFaceF`); on the tables of an instance it is that of the record of `D₀` (`tFaceF_seed`). One machine writes
it from an address (`faceFormsEmitP`, `faceFormsEmitP_run`). A content times fixed scalars is written in closed form
(`scalarsF_emit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)

/-! ## From the tables -/

section Tables

variable (C : EntranceCodes) (B : EntranceBoxData) (w : Bool → List ℕ → ℕ → ℕ) (b : BoardIn)

/-- The pairs of sectors of the darts of a list taken two at a time. -/
def tPairsFs : List ℕ → List FTree
  | dR :: dL :: l => tPairF C B w b dR dL :: tPairsFs l
  | _ => []

theorem tPairsFs_eq : ∀ l : List ℕ, tPairsFs C B w b l =
    (List.range (l.length / 2)).map fun i => tPairF C B w b (l.getD (2 * i) 0) (l.getD (2 * i + 1) 0)
  | dR :: dL :: l => by
      rw [tPairsFs, tPairsFs_eq l, List.length_cons, List.length_cons,
        show (l.length + 1 + 1) / 2 = l.length / 2 + 1 by omega, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      congr 1
  | [] => rfl
  | [_] => by simp [tPairsFs]

/-- The content of the face of a dart with its form, as a tree of steps. -/
def tFaceF (d : ℕ) : FTree := juxtsD (.box none none 0 C.edgeBox []) (tPairsFs C B w b (tWalk b d).reverse)

end Tables

section Seed

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (B : EntranceBoxData) (x : Input D) (w : Bool → List ℕ → ℕ → ℕ)

theorem tPairsFs_seed : ∀ l : List (Fin (board D x).dartCount),
    tPairsFs C B w (seedTables x) (l.map Fin.val) = pairsFs C x (siteWeight x w) B l
  | dR :: dL :: l => by simp only [List.map_cons, tPairsFs, pairsFs, tPairsFs_seed l, tPairF_seed]
  | [] => rfl
  | [_] => rfl

theorem tFaceF_seed (d : Fin (board D x).dartCount) :
    tFaceF C B w (seedTables x) d.val = faceF C x (siteWeight x w) B d := by
  rw [tFaceF, tWalk_seed, ← List.map_reverse, tPairsFs_seed, faceF]
  cases pairsFs C x (siteWeight x w) B (faceWalk x d).reverse <;> rfl

end Seed

/-! ## Fixed scalars -/

section Scalars

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ : ℕ) (wd : ℕ → Word)

theorem scalarsF_size : ∀ (cs : List ℕ) (t : FTree), (scalarsF cs t).size = t.size + 2 * cs.length
  | [], t => rfl
  | c :: cs, t => by
      have := scalarsF_size cs (.scalar c t)
      unfold scalarsF at this ⊢
      rw [List.foldl_cons, this]
      simp [FTree.size]; ring

theorem scalarsF_wires : ∀ (cs : List ℕ) (t : FTree), (scalarsF cs t).wires ops wd = t.wires ops wd
  | [], t => rfl
  | c :: cs, t => by
      have := scalarsF_wires cs (.scalar c t)
      unfold scalarsF at this ⊢
      rw [List.foldl_cons, this]
      rfl

/-- **The nodes of a content times fixed scalars**: the content, then two nodes for each scalar. -/
theorem scalarsF_emit : ∀ (cs : List ℕ) (t : FTree) (base : ℕ),
    ((scalarsF cs t).emit ops banks base₀ wd base).1 = (t.emit ops banks base₀ wd base).1 ++
      (cs.mapIdx fun k c => [ENode.scalar c (base + t.size + 2 * k - 2),
        ENode.scalar c (base + t.size + 2 * k - 1)]).flatten
  | [], t, base => by simp [scalarsF]
  | c :: cs, t, base => by
      have := scalarsF_emit cs (.scalar c t) base
      unfold scalarsF at this ⊢
      rw [List.foldl_cons, this]
      simp only [FTree.emit, FTree.length_emit, FTree.emit_form, List.mapIdx_cons, List.flatten_cons,
        List.append_assoc, FTree.size, Nat.mul_zero, Nat.add_zero, List.cons_append, List.singleton_append,
        List.nil_append]
      have := t.two_le_size
      congr 3
      refine congrArg List.flatten (List.mapIdx_eq_mapIdx_iff.2 fun i _ => ?_)
      simp only [List.cons.injEq, ENode.scalar.injEq, true_and, and_true]
      constructor <;> omega

end Scalars

/-! ## The machine -/

section Machine

variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData}
  (M : EntranceFormMachines C w K ops B) (banks : Program BoardIn (List ℕ) boardInBits LNB)
  (base₀ : Program BoardIn ℕ boardInBits NB)

/-- The pair of sectors read with a dart and the tables. -/
def facePairPFT : PFTree ((ℕ × ℕ) × DartIn) (prodBitEncoding (prodBitEncoding NB NB) dartInBits) :=
  (pairPFT M).comap ((projectFirst _ dartInBits).fanout (dB.comp (projectSecond _ dartInBits)))

/-- The content of a face without pairs. -/
def emptyFacePFT (C : EntranceCodes) : PFTree DartIn dartInBits :=
  .box (constant _ _ none) (constant _ _ none) (natProgram 0) (natProgram C.edgeBox) (constant _ _ [])

/-- **The machine of the content of the face of a dart with its form.** -/
def faceFormsEmitP : Program (DartIn × ℕ) (List ENode × BVForm) (PTree.inBits dartInBits) PFTree.outFBits :=
  juxtsEmitP M (banks.comp dB) (base₀.comp dB) facePairsP (0, 0) (facePairPFT M) (emptyFacePFT C)

theorem faceFormsEmitP_run (wd : ℕ → Word) (d : ℕ) (b : BoardIn) (base : ℕ)
    (hw : ∀ p ∈ facePairsP.run (d, b), (pairPFT M).WordsAt wd (p, b)) :
    (faceFormsEmitP M banks base₀).run ((d, b), base) =
      (tFaceF C B w b d).emit ops (banks.run b) (base₀.run b) wd base := by
  rw [faceFormsEmitP, juxtsEmitP_run M _ _ _ _ _ _ wd]
  · rw [tFaceF, tPairsFs_eq, facePairsP_run, List.map_map]
    simp only [Function.comp_def, facePairPFT, PFTree.eval_comap, pairPFT_eval, Program.fanout_run,
      projectFirst_run, Program.comp_run, projectSecond_run, emptyFacePFT, PFTree.eval, constant_run, natProgram_run]
  · intro p hp
    rw [facePairPFT, PFTree.wordsAt_comap]
    exact hw p hp
  · trivial

end Machine

end SymPlGH.Paper.Section14Record
