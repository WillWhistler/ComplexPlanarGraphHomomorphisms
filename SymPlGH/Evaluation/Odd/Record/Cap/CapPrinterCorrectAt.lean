module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrinterAt
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrinterCorrect

@[expose] public section

attribute [local simp] Function.swap

/-!
# The correctness of the printer of the tables of the cap system at the members of a family

Lemmas 15.17 and 15.24.

On a shaped input read at every position whose two trees are actual, with its word of pieces read at the member `i₀`
and the transport along it defined, the entries printed for the compressed cup tree `v′` are the preorder entries of
its tree of the fold at the members of the family, and those of a label are the entries of the fold of the ambient
track of the label on the same tree (`PhaseWire.relabel_preEntriesAt`). When the capped folds return their roots, the
fold of `v′` computes the tables of the family of the corner at its keys and the vector tables of this family at `v′`
and its line multiples, and the fold of a label the vector tables of the same family at the ambient vector of the label
(`PhaseWire.capRootsAt_eval`). When the word reaches no member, the member cuts its readers to zero, so the corner acts
as zero and every member of the family of the labels is zero (`PhaseWire.capPrinterAt_correct`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PTree PhysTreeInput physTreeInputBits)
open SymPlGH.Complexity.TM2ThreadedListFold
open RecordDatum JoinCore JoinProg KeyProg CombProg
open Bend
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The empty word -/

namespace PhaseComp

open VerificationData (zeroBlk)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **The vector block of the family of a list of labels on the empty word** at a member: every member is the corner
applied to the unit, so the block of every member is that of the corner. -/
theorem vBlk_labelFamily_nilAt (D : C.NMor [] []) (labs : List (List (ℕ × ℕ)))
    (v : Matrix (R.Reg × WordIdx R.letterDim (([] : List (Fin V.pieces)).map V.base)) (R.Reg × Unit) L.K) :
    vBlk R (labelFamily [] D labs) v = labs.map fun _ =>
      List.ofFn fun t : Fin (Fintype.card R.Reg) => List.ofFn fun s : Fin (Fintype.card R.Reg) =>
        (R.adj (stateMat [] D) * v) ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm s, ()) := by
  have hm : ∀ j, labelFamily [] D labs j = stateMat [] D := fun j => by
    unfold labelFamily
    exact Matrix.mul_one _
  unfold vBlk
  simp only [hm]
  rw [List.ofFn_const, List.map_const']

/-- **The first block of the family of a node on the empty word at a vector** is the block of the corner: the family is
empty only when the corner is zero. -/
theorem vBlk_labelFamily_nil_headAt (D : C.NMor [] []) (labs : List (List (ℕ × ℕ)))
    (hfam : IsNodeFamily laws (stateMat [] D) (labelFamily [] D labs))
    (v : Matrix (R.Reg × WordIdx R.letterDim (([] : List (Fin V.pieces)).map V.base)) (R.Reg × Unit) L.K) :
    (vBlk R (labelFamily [] D labs) v)[0]?.getD (zeroBlk R) =
      List.ofFn fun t : Fin (Fintype.card R.Reg) => List.ofFn fun s : Fin (Fintype.card R.Reg) =>
        (R.adj (stateMat [] D) * v) ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm s, ()) := by
  rw [vBlk_labelFamily_nilAt]
  cases labs with
  | cons ℓ labs => rfl
  | nil =>
    have h0 : stateMat [] D = 0 := by
      have h := hfam.mem_span_nil
      have : IsEmpty (Fin ([] : List (List (ℕ × ℕ))).length) := Fin.isEmpty'
      rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h
      exact h
    rw [h0]
    simp [zeroBlk, RecordDatum.adj]

/-- **The vector block of a family that is zero** is a zero block for each member. -/
theorem vBlk_labelFamily_of_zero {U : List (Fin V.pieces)} (D : C.NMor [] U) (h0 : stateMat U D = 0)
    (labs : List (List (ℕ × ℕ))) (v : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) :
    vBlk R (labelFamily U D labs) v = labs.map fun _ => zeroBlk R := by
  have hm : ∀ j, labelFamily U D labs j = 0 := fun j => by
    unfold labelFamily
    rw [h0, Matrix.zero_mul]
  unfold vBlk
  simp only [hm]
  rw [List.ofFn_const, List.map_const']
  congr 1
  simp [zeroBlk, RecordDatum.adj]

end PhaseComp

namespace PhaseWire

open VerificationData (EntryU x₀U codesAt zeroBlk recordRaw_tokensV)
open VerShared (classLetters_of_eq colourPairsProgram_run vTab_vops_one word_nestU_of_treeRep coeffs_ambTrack ambTrack
  dim_ambTrack ambTrack_vec trackU_root dim_trackU)
open VerShared (opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V}

section Correct

variable (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ} (eι : F.ι ≃ Fin M) (P : PhaseRecipe R laws) {dc : ℕ}
  (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)
  (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)

/-- **The capped fold of the tree of the fold of a tree returns its root**, for every tree whose word of pieces is
read at its member and along which the transport from its member is defined, with the identity as the only line
matrix of the root. -/
def BaseFoldCapAt (Cl : Type) [Fintype Cl] [DecidableEq Cl] (dmax cg Cf ef : ℕ) : Prop :=
  ∀ (gc : ℕ → ℕ) (G : ℕ → Cl) (code : Cl → ℕ), Function.Injective code →
    ∀ (letterOf : Cl → Option (Fin V.pieces)), gc = code ∘ G → (∀ k, gc k ≤ cg) →
    ∀ (i : F.ι) (d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
    ts.length = T.leaves → ps.length = countSome ts →
    (∀ q (hq : q < ps.length), letterOf (G q) = some ps[q]) → (F.trm i ps).isSome → (F.F i).LiveWord ps →
    d ≤ (R.dimMax dmax + 1) ^ R.lenMax →
    (EvenProg.boundedFold (stackXBits (recPres L) A.keyExtAt) (entryXBits (recPres L) A.keyExtAt)
        (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt) [] Cf ef).run
      ([], ((Wa.jvU F eι [1] gc i 0 d T ts ps).preEntries (valX₀ A.keyExtAt)).reverse) =
      [(Wa.jvU F eι [1] gc i 0 d T ts ps).eval (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt]

/-- **The capped fold along a track of coefficient values with one vector at every node returns its root**, for every
tree of intervals whose leaves have at most one piece, whose word is read at its member and along which the transport
from its member is defined. -/
def LabelFoldCapAt (Cl : Type) [Fintype Cl] [DecidableEq Cl] (cg Cf ef : ℕ) : Prop :=
  ∀ (gc : ℕ → ℕ) (G : ℕ → Cl) (code : Cl → ℕ), Function.Injective code →
    ∀ (letterOf : Cl → Option (Fin V.pieces)), gc = code ∘ G → (∀ k, gc k ≤ cg) →
    ∀ (i : F.ι) {t : ITree V.pieces} (S : VerShared.VTrack (V := V) t), t.SmallLeaves → S.Coeffs 1 →
    (∀ q (hq : q < t.word.length), letterOf (G q) = some t.word[q]) → (F.trm i t.word).isSome →
    (F.F i).LiveWord t.word →
    (EvenProg.boundedFold (stackXBits (recPres L) A.keyExtAt) (entryXBits (recPres L) A.keyExtAt)
        (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt) [] Cf ef).run
      ([], ((Wa.jvOfTrack F eι [1] gc i 0 S).preEntries (valX₀ A.keyExtAt)).reverse) =
      [(Wa.jvOfTrack F eι [1] gc i 0 S).eval (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt]

variable {Wa F eι}

/-- **The fold of the compressed cup tree and the folds of the labels compute the tables and vector tables of one
family** (Section 15): on a shaped input whose two trees are actual, with its word of
pieces read at the member `i₀` and the transport along it defined, when the capped folds return their roots, the fold
of `v′` gives the tables of the family of the corner at keys whose first key is the identity, the family being a
family of the node, and its vector table at `v′` first; the fold of the ambient vector of every label gives the vector
table of the same family at the ambient vector first. -/
theorem capRootsAt_eval (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates) (i₀ : F.ι) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    {dmax cg Cf ef : ℕ} (hK₀ : BaseFoldCapAt Wa F eι Cl dmax cg Cf ef) (hK₁ : LabelFoldCapAt Wa F eι Cl cg Cf ef)
    (x : ShapedInput R) (TA : DTree (DNode R) × List (Option (Fin R.letters)))
    (hTA : R.treeOf laws x.tree x.treeLabels = some TA)
    (B : DTree (DNode R) × List (Option (Fin R.letters))) (hTB : R.cupTreeOf laws x.caps x.capLabels = some B)
    {V' : Matrix (R.Reg × WordIdx R.letterDim x.word) (R.Reg × Unit) L.K}
    (hV' : R.TreeRep laws V' (some (R.vPrimeTree laws (w := x.word) (treeVertices R.slotAct x.tree x.treeLabels)
      (List.finRange x.word.length) B)))
    (ps : List (Fin V.pieces)) (hpsb : ps.map V.base = x.word) (W : List (Fin V.pieces))
    (hWw : (DTree.nestU (R.vPrimeTree laws (w := x.word) (treeVertices R.slotAct x.tree x.treeLabels)
      (List.finRange x.word.length) B).1 (R.vPrimeTree laws (w := x.word) (treeVertices R.slotAct x.tree x.treeLabels)
      (List.finRange x.word.length) B).2 ps).word = W)
    (hWb : W.map V.base = x.word) (G : ℕ → Cl) (code : Cl → ℕ) (hcode : Function.Injective code)
    (letterOf : Cl → Option (Fin V.pieces)) (hgcb : ∀ k, code (G k) ≤ cg)
    (hlet : ∀ q (hq : q < ps.length), letterOf (G q) = some ps[q]) (hsome : (F.trm i₀ ps).isSome)
    (hlw : (F.F i₀).LiveWord ps) (D : (F.F i₀).NMor [] W)
    (hD : D.ω = opCoords W (V.classAverageOp W fun q => G q.val)) :
    ∃ (labs₀ : List (List (ℕ × ℕ)))
      (ops : List (Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base))
        L.K)) (h0 : 0 < ops.length),
      ops.get ⟨0, h0⟩ = 1 ∧
      IsNodeFamily laws (PhaseComp.stateMat W D) (PhaseComp.labelFamily W D labs₀) ∧
      (Wa.capRootAt F eι i₀ Cf ef
          (((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x).2.1.map (R.physCodes pc hpc).dec)
          ((ps.map Fin.val).zip (codesAt (code ∘ G) 0 ps.length))).1.1 =
        semTab R (PhaseComp.labelFamily W D labs₀) ops ∧
      (∃ rest, (Wa.capRootAt F eι i₀ Cf ef
          (((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x).2.1.map (R.physCodes pc hpc).dec)
          ((ps.map Fin.val).zip (codesAt (code ∘ G) 0 ps.length))).1.2.1 =
        vBlk R (PhaseComp.labelFamily W D labs₀)
          (V'.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.cast (congrArg (WordIdx R.letterDim) hWb))) id) ::
            rest) ∧
      ∀ ℓ : List (ℕ × ℕ), ∃ rest, (Wa.capRootLAt F eι i₀ Cf ef
          (((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x).2.1.map (R.physCodes pc hpc).dec)
          ((ps.map Fin.val).zip (codesAt (code ∘ G) 0 ps.length)) ℓ).1.2.1 =
        vBlk R (PhaseComp.labelFamily W D labs₀) (ambVec laws (W.map V.base) ℓ) :: rest := by
  classical
  rw [recordRaw_tokensV P pc hpc x TA hTA B hTB]
  generalize R.vPrimeTree laws (w := x.word) (treeVertices R.slotAct x.tree x.treeLabels)
    (List.finRange x.word.length) B = B' at hV' hWw ⊢
  obtain ⟨T, ts⟩ := B'
  subst hWw
  obtain ⟨s, hts, hwf, hlv, -, htyped, hlt', -⟩ := id hV'
  have hl : ts.length = T.leaves := hlv.symm
  have hps : ps.length = countSome ts := by
    rw [hts, countSome_slotTypes, ← hpsb, List.length_map]
  have hword : (DTree.nestU T ts ps).word = ps := DTree.word_nestU T ts ps hl hps
  have hlet₀ : ∀ q (hq : q < (DTree.nestU T ts ps).word.length),
      letterOf (G q) = some (DTree.nestU T ts ps).word[q] := by
    intro q hq
    have hq' : q < ps.length := by rw [← hword]; exact hq
    rw [List.getElem_of_eq hword hq]
    exact hlet q hq'
  have hlive' : (F.F i₀).LiveWord (DTree.nestU T ts ps).word := by
    rw [hword]
    exact hlw
  have hsome' : (F.trm i₀ (DTree.nestU T ts ps).word).isSome := by
    rw [hword]
    exact hsome
  obtain ⟨gc, hgc⟩ : ∃ gc : ℕ → ℕ, gc = code ∘ G := ⟨_, rfl⟩
  rw [← hgc]
  have hgcb' : ∀ k, gc k ≤ cg := fun k => by rw [hgc]; exact hgcb k
  have hd1 : R.dEdgeDim none ≤ (R.dimMax dmax + 1) ^ R.lenMax := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hsm := DTree.smallLeaves_nestU (p := V.pieces) T ts ps
  have hent : progEntriesAt Wa F eι [1] (eι i₀).val (PNode.root true :: (DTree.flatOf T ts).map (R.physTok true))
      ((ps.map Fin.val).zip (codesAt gc 0 ps.length)) =
      (Wa.jvU F eι [1] gc i₀ 0 (R.dEdgeDim none) T ts ps).preEntries (x₀U L.K) := by
    rw [progEntriesAt_root, progEntriesAt_eq hF true i₀ 0 (DTree.flatOf T ts) ps
      (by rw [DTree.letters_flatOf T ts hl]; exact hps) hsome,
      ← preEntries_jvU hF i₀ 0 none T ts ps hwf htyped hlt' hl hps hsome]
  have hroot₀ : Wa.capRootAt F eι i₀ Cf ef (PNode.root true :: (DTree.flatOf T ts).map (R.physTok true))
      ((ps.map Fin.val).zip (codesAt gc 0 ps.length)) =
      ((Wa.foldU F [1] gc i₀ 0 (R.dEdgeDim none) T ts ps).toJV.eval (recPres L) R.conj (Fintype.card R.Reg),
        extAt F eι gc i₀ 0 (DTree.nestU T ts ps).word) := by
    unfold capRootAt capFoldRootAt
    rw [hent]
    exact (congrArg (fun st => st[0]?.getD (valX₀ A.keyExtAt))
      (hK₀ gc G code hcode letterOf hgc hgcb' i₀ (R.dEdgeDim none) T ts ps hl hps hlet hsome hlw hd1)).trans
      (jvU_eval (Wa := Wa) (F := F) (eι := eι) (Γ₀ := [1]) (gc := gc) R.conj (Fintype.card R.Reg) i₀ 0
        (R.dEdgeDim none) T ts ps hl hps)
  obtain ⟨labs₀, heval, -, hfam, -⟩ := foldU_eval (Wa := Wa) (F := F) (Γ₀ := [1]) (gc := gc) hA hF hW hC hAL hlive
    G code hcode letterOf hgc i₀ (R.dEdgeDim none) T ts ps hl hps hlet hsome hlw D hD
  have hlet' : ∀ q (hq : q < (DTree.nestU T ts ps).word.length),
      letterOf (G (0 + q)) = some (DTree.nestU T ts ps).word[q] := fun q hq => by
    rw [Nat.zero_add]
    exact hlet₀ q hq
  have hD' : D.ω = opCoords (DTree.nestU T ts ps).word
      (V.classAverageOp (DTree.nestU T ts ps).word fun q => G (0 + q.val)) := by
    simp only [Nat.zero_add]
    exact hD
  have hvec₀ : (V.trackU (R.dEdgeDim none) T ts ps).vec 0 =
      V'.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.cast (congrArg (WordIdx R.letterDim) hWb))) id := by
    rw [show (V.trackU (R.dEdgeDim none) T ts ps).vec 0 = (V.trackU 1 T ts ps).vec 0 from rfl]
    exact trackU_root (M := V') T ts hV' ps hpsb hWb
  have hh0 : 0 < (Wa.keysAt F i₀ (DTree.nestU T ts ps)).length := by
    rw [length_keysAt]
    omega
  refine ⟨labs₀, Wa.keysAt F i₀ (DTree.nestU T ts ps), hh0, keysAt_get_zero i₀ _ hh0, hfam, ?_, ?_,
    fun ℓ => ?_⟩
  · rw [hroot₀, heval]
  · obtain ⟨rest, hrest⟩ := vTab_vops_one (V.trackU (R.dEdgeDim none) T ts ps) (dim_trackU _ _ _ _)
      (PhaseComp.labelFamily _ D labs₀)
    refine ⟨rest, ?_⟩
    rw [hroot₀, heval]
    exact hrest.trans (by rw [hvec₀])
  · have hrel : (relabelProgramAt Wa F eι [1]).run (ℓ, progEntriesAt Wa F eι [1] (eι i₀).val
        (PNode.root true :: (DTree.flatOf T ts).map (R.physTok true)) ((ps.map Fin.val).zip (codesAt gc 0 ps.length))) =
        (Wa.jvOfTrack F eι [1] gc i₀ 0 (V.ambTrack [ℓ] (DTree.nestU T ts ps) 0)).preEntries (x₀U L.K) := by
      refine (relabelProgramAt_run Wa F eι [1] ℓ _).trans ?_
      rw [hent, jvU_eq_jvOfTrack hF i₀ 0 _ T ts ps hl hps]
      exact relabel_preEntriesAt ℓ i₀ 0 _ hsm
    have hrootL : Wa.capRootLAt F eι i₀ Cf ef (PNode.root true :: (DTree.flatOf T ts).map (R.physTok true))
        ((ps.map Fin.val).zip (codesAt gc 0 ps.length)) ℓ =
        ((Wa.foldOfTrack F [1] gc i₀ 0 (V.ambTrack [ℓ] (DTree.nestU T ts ps) 0)).toJV.eval (recPres L) R.conj
          (Fintype.card R.Reg), extAt F eι gc i₀ 0 (DTree.nestU T ts ps).word) := by
      unfold capRootLAt capFoldRootAt
      rw [hrel]
      exact (congrArg (fun st => st[0]?.getD (valX₀ A.keyExtAt))
        (hK₁ gc G code hcode letterOf hgc hgcb' i₀ (V.ambTrack [ℓ] (DTree.nestU T ts ps) 0) hsm
          (coeffs_ambTrack ℓ _ 0) hlet₀ hsome' hlive')).trans
        (jvOfTrack_eval Wa F eι [1] gc R.conj (Fintype.card R.Reg) i₀ 0 _)
    obtain ⟨labsℓ, hevalℓ, -, -, -⟩ := foldOfTrack_eval (Wa := Wa) (F := F) (Γ₀ := [1]) (gc := gc) hA hF hW hC hAL
      hlive G code hcode letterOf hgc i₀ 0 (V.ambTrack [ℓ] (DTree.nestU T ts ps) 0) hsm hlet' hsome' hlive' D hD'
    have hfv := forgetV_jvOfTrack (Wa := Wa) (F := F) (eι := eι) (Γ₀ := [1]) (gc := gc) [1] R.conj
      (Fintype.card R.Reg) i₀ 0 (V.trackU (R.dEdgeDim none) T ts ps) (V.ambTrack [ℓ] (DTree.nestU T ts ps) 0)
    rw [← jvU_eq_jvOfTrack hF i₀ 0 _ T ts ps hl hps,
      jvU_eval (Wa := Wa) (F := F) (eι := eι) (Γ₀ := [1]) (gc := gc) R.conj (Fintype.card R.Reg) i₀ 0
        (R.dEdgeDim none) T ts ps hl hps,
      jvOfTrack_eval Wa F eι [1] gc R.conj (Fintype.card R.Reg) i₀ 0, heval, hevalℓ] at hfv
    have hlabs : labs₀ = labsℓ := congrArg (fun z => z.2.1) hfv
    obtain ⟨rest, hrest⟩ := vTab_vops_one (V.ambTrack [ℓ] (DTree.nestU T ts ps) 0) (dim_ambTrack _ _ _)
      (PhaseComp.labelFamily _ D labs₀)
    refine ⟨rest, ?_⟩
    rw [hrootL, hevalℓ, ← hlabs]
    refine hrest.trans ?_
    rw [ambTrack_vec [ℓ] _ 0 0 hsm (by simp), List.drop_zero]
    rfl

/-- **The printer of the tables of the cap system prints the vector tables of the family of the labels at `Π c^*`**
(Lemma 15.24): on a shaped input read at every position whose two trees are
actual, with the word of pieces `ps` read from the compressed cup tree and read at the member `i₀`, the word `W` of its
tree of intervals and a class map `G` refining the pieces with codes `code ∘ G`, for every corner `D` of the class map
at `i₀` and every list of labels; when the word reaches a member, on a nonempty word through the readout and on the
empty word because every member of the family of the labels is the corner applied to the unit; when it reaches none,
because the corner acts as zero. -/
theorem capPrinterAt_correct (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates) (i₀ : F.ι) (hlive₀ : ∀ p, (F.F i₀).Live p)
    {Cl : Type} [Fintype Cl] [DecidableEq Cl] {dmax cg Cf ef : ℕ}
    (hK₀ : BaseFoldCapAt Wa F eι Cl dmax cg Cf ef) (hK₁ : LabelFoldCapAt Wa F eι Cl cg Cf ef)
    (x : ShapedInput R) (hx : x.IsRead) (TA : DTree (DNode R) × List (Option (Fin R.letters)))
    (hTA : R.treeOf laws x.tree x.treeLabels = some TA)
    (B : DTree (DNode R) × List (Option (Fin R.letters))) (hTB : R.cupTreeOf laws x.caps x.capLabels = some B)
    (ps : List (Fin V.pieces)) (hpsb : ps.map V.base = x.word)
    (hpcs : R.rawPieces (R.physCodes pc hpc) pa ((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x).2.1 =
      ps.map Fin.val)
    (W : List (Fin V.pieces))
    (hWw : (DTree.nestU (R.vPrimeTree laws (w := x.word) (treeVertices R.slotAct x.tree x.treeLabels)
      (List.finRange x.word.length) B).1 (R.vPrimeTree laws (w := x.word) (treeVertices R.slotAct x.tree x.treeLabels)
      (List.finRange x.word.length) B).2 ps).word = W)
    (hWb : W.map V.base = x.word) (hpa : ∀ a ∈ Set.range V.base, ∀ i, (V.slotOf (pa a (some i)) : ℕ) = i.val)
    (hsel : W = treeSel R.slotAct (R.pieceOfTable pa) x.tree x.treeLabels)
    (sx sy : WordIdx V.spin W) (G : ℕ → Cl) (code : Cl → ℕ)
    (hcode : Function.Injective code) (letterOf : Cl → Option (Fin V.pieces)) (hgcb : ∀ k, code (G k) ≤ cg)
    (hlet : ∀ q (hq : q < ps.length), letterOf (G q) = some ps[q])
    (hcodes : ∀ (k : ℕ) (hk : k < W.length), V.colourCode (V.colourOf W sx sy ⟨k, hk⟩) = code (G k))
    (D : (F.F i₀).NMor [] W) (hD : D.ω = opCoords W (V.classAverageOp W fun q => G q.val))
    (labs : List (List (ℕ × ℕ))) :
    (Wa.capPrinterAt F eι P pc hpc pa i₀ Cf ef).run
        (((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x, (wordIdxNats sx, wordIdxNats sy)), labs) =
      vTab R (PhaseComp.labelFamily W D labs) ((F.F i₀).costateVecs x W hWb) := by
  classical
  have hrepB : R.TreeRep laws (R.adj (R.termX laws x.caps x.capLabels)) (some B) := by
    have h := R.cupTreeOf_rep laws x.isCaps x.capLabels
    rw [hTB] at h
    exact R.cupRep_treeRep laws _ _ h
  obtain ⟨V', hV', -⟩ := R.rep_vPrimeTree laws (treeVertices R.slotAct x.tree x.treeLabels) 0
    (List.finRange x.word.length) B _ hrepB
  have hWps : W = ps := hWw.symm.trans (word_nestU_of_treeRep (V := V) _ hV' ps hpsb)
  have hpairs : colourPairsProgram.run (ps.map Fin.val, (wordIdxNats sx, wordIdxNats sy)) =
      (ps.map Fin.val).zip (codesAt (code ∘ G) 0 ps.length) := by
    have hcl : List.ofFn (fun i => V.colourCode (V.colourOf W sx sy i)) = codesAt (code ∘ G) 0 ps.length := by
      apply List.ext_getElem (by simp [codesAt, hWps])
      intro k h₁ h₂
      simp only [List.getElem_ofFn, codesAt, List.getElem_map, List.getElem_range, Nat.zero_add, Function.comp_apply]
      exact hcodes k (by simpa using h₁)
    have e1 : ps.map Fin.val = W.map Fin.val := by rw [hWps]
    rw [e1, colourPairsProgram_run, hcl]
  rw [capPrinterAt_run Wa F eι P pc hpc pa i₀ Cf ef ((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x)
    (wordIdxNats sx) (wordIdxNats sy) labs, hpcs, hpairs]
  have hletW : ∀ q (hq : q < W.length), letterOf (G q) = some W[q] := fun q hq => by
    rw [List.getElem_of_eq hWps hq]
    exact hlet q _
  have hcls : ∀ a b : Fin W.length, G a.val = G b.val → W.get a = W.get b := by
    intro a b hab
    have h1 := hletW a.val a.isLt
    have h2 := hletW b.val b.isLt
    rw [hab] at h1
    exact Option.some_injective _ (h1.symm.trans h2)
  have hlw : (F.F i₀).LiveWord ps := fun p _ => hlive₀ p
  by_cases hsome : (F.trm i₀ ps).isSome
  · have hcode₀ : F.memFold eι (eι i₀).val (ps.map Fin.val) < M := by
      rw [PhaseFamily.memFold_code eι hF i₀ ps hsome]
      exact (eι _).isLt
    obtain ⟨labs₀, ops, h0, hgram, hfam, htab, ⟨rest₀, hvt₀⟩, hvtL⟩ := capRootsAt_eval P pc hpc hA hF hW hC hAL
      hlive i₀ hK₀ hK₁ x TA hTA B hTB hV' ps hpsb W hWw hWb G code hcode letterOf hgcb hlet hsome hlw D hD
    have hP := PhaseComp.pieceProj_mul_stateMat_corner hA (hAL i₀) (fun q : Fin W.length => G q.val) hcls D hD
    have hfix : ∀ j, atUnit (R.regAlgebra laws) (pieceProj laws V.reader (F.F i₀).comp W) *
        PhaseComp.labelFamily W D labs₀ j = PhaseComp.labelFamily W D labs₀ j := by
      intro j
      rw [← (hfam.1 j).2, ← Matrix.mul_assoc, hP]
    have hvv := (F.F i₀).vBlk_vPrime_costateVecsAt x hx W hWb hpa hsel hTB hV' _ hfix
    rw [capOutAt, ite_eq_left hcode₀]
    by_cases hn : (ps.map Fin.val).length = 0
    · rw [ite_eq_left hn, hvt₀]
      have hps0 : ps = [] := List.eq_nil_of_length_eq_zero (by simpa using hn)
      subst hps0
      subst hWps
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [hvv, PhaseComp.vBlk_labelFamily_nil_headAt D labs₀ hfam]
      show _ = [vBlk R _ _]
      rw [PhaseComp.vBlk_labelFamily_nilAt]
    · rw [ite_eq_right hn, htab, hvt₀]
      have hL : (labs.map fun ℓ => (Wa.capRootLAt F eι i₀ Cf ef
          (((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x).2.1.map (R.physCodes pc hpc).dec)
          ((ps.map Fin.val).zip (codesAt (code ∘ G) 0 ps.length)) ℓ).1.2.1.take 1).flatten =
          vTab R (PhaseComp.labelFamily W D labs₀) (labs.map (ambVec laws (W.map V.base))) := by
        rw [← flatten_vTab_singleton R _ (ambVec laws (W.map V.base)) labs]
        refine congrArg List.flatten (List.map_congr_left fun ℓ _ => ?_)
        obtain ⟨rest, hrest⟩ := hvtL ℓ
        rw [hrest]
        rfl
      have hne : W.map V.base ≠ [] := by
        intro h
        apply hn
        rw [List.length_map, ← hWps]
        exact List.length_eq_zero_iff.mpr (List.map_eq_nil_iff.mp h)
      have hDadj := PhaseComp.stateMat_corner_adj (hAL i₀) (fun q : Fin W.length => G q.val) hcls D hD
      have hv := (F.F i₀).rightLinVec_costateVecs x W hWb
      rw [hL, List.take_succ_cons, List.take_zero, hvv, List.singleton_append]
      exact PhaseComp.readoutProgram_labelFamilyAt W D hDadj _ (hfam.corner_family hne) _ hv labs ops ⟨0, h0⟩
        hgram
  · have hnone : F.trm i₀ ps = none := Option.not_isSome_iff_eq_none.mp hsome
    have hcode₀ : ¬ F.memFold eι (eι i₀).val (ps.map Fin.val) < M := by
      rw [PhaseFamily.memFold_none eι hF i₀ ps hnone]
      exact lt_irrefl M
    have h0 : PhaseComp.stateMat W D = 0 :=
      PhaseComp.stateMat_eq_zero_of_readers hA D (by rw [hWps]; exact hF.trm_none i₀ ps hnone)
    rw [capOutAt, ite_eq_right hcode₀]
    show _ = [vBlk R _ _]
    rw [PhaseComp.vBlk_labelFamily_of_zero D h0]

end Correct

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
