module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFormSimOcc
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceOccTrace
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceSteps
public import SymPlGH.Paper.Section14RecordPlusCloseMain

/-!
# The stored form of a box of the entrance

The completed map of a box of the entrance, the map from the base vectors of its banks, is written next to the box
(`boxStep`). Its expansion is the local tensor of the map with its legs, that of the box the local tensor of the box
with its legs: the legs of the targets differ only in their labels, the legs of the source of the map are new
letters, and neither carries an occurrence of a node of nonempty word (`boxStep_sim`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P}

/-! ## The legs of a local tensor -/

section Legs

variable (ws : WordProgram)

theorem eraseL_readsAt (i i' : ℕ) : ∀ (v : Word) (off off' : ℕ),
    eraseL (Cat.readsAt ws (Cat.legTag ws i 0) off v) = eraseL (Cat.readsAt ws (Cat.legTag ws i' 0) off' v)
  | [], _, _ => rfl
  | a :: v, off, off' => by
    simp only [PlusCatalogue.readsAt, eraseL, PlusCatalogue.legTag]
    rw [eraseL_readsAt i i' v (off + 1) (off' + 1)]

theorem length_runTgt_readsAt (i : ℕ) : ∀ (v : Word), (∀ a ∈ v, a ∈ Cat.letters) → ∀ off : ℕ,
    (runTgt (Cat.plusProgram ws) (Cat.readsAt ws (Cat.legTag ws i 0) off v) 0).length = v.length
  | [], _, _ => by simp [PlusCatalogue.readsAt, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr ws]
  | a :: v, hv, off => by
    simp only [PlusCatalogue.readsAt, runTgt, List.length_append, PlusCatalogue.legTag, List.length_map,
      List.length_range, List.length_cons]
    rw [runTgt_offset, List.length_map, length_runTgt_readsAt i v (fun b hb => hv b (by simp [hb])) (off + 1)]
    simp [portWordAt, Cat.word_leafAddr ws a (hv a (by simp)), WordNode.dualWord] <;> omega

theorem length_runSrc_readsAt (i : ℕ) : ∀ (v : Word), (∀ a ∈ v, a ∈ Cat.letters) → ∀ off : ℕ,
    (runSrc (Cat.plusProgram ws) (Cat.readsAt ws (Cat.legTag ws i 0) off v) 0).length = v.length
  | [], _, _ => by simp [PlusCatalogue.readsAt, runSrc, lettersAt, portWordAt, Cat.word_emptyAddr ws]
  | a :: v, hv, off => by
    simp only [PlusCatalogue.readsAt, runSrc, List.length_append, PlusCatalogue.legTag, lettersAt, List.length_map,
      List.length_range, List.length_cons]
    rw [runSrc_offset, List.length_map, length_runSrc_readsAt i v (fun b hb => hv b (by simp [hb])) (off + 1)]
    simp [portWordAt, Cat.word_leafAddr ws a (hv a (by simp)), WordNode.dualWord] <;> omega

/-- **The legs of a local tensor carry no occurrence of a node of nonempty word.** -/
theorem not_occAt_readsAt (i : ℕ) {Q : ℕ} (hQ : Q < Cat.n0 ws) (hL : 0 < ((Cat.plusProgram ws).word Q).length) :
    ∀ (v : Word), (∀ a ∈ v, a ∈ Cat.letters) → ∀ (off : ℕ) (B : OccBlock),
      ¬ OccAt (Cat.plusProgram ws) (Cat.readsAt ws (Cat.legTag ws i 0) off v) Q B
  | [], _, off, B, ⟨e, he, _, bp, hbp, _, hkd⟩ => by
    simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_singleton] at he
    subst he
    simp only [leafPorts, List.mem_singleton] at hbp
    subst hbp
    rw [portOccs_empty hL] at hkd; simp at hkd
  | a :: v, hv, off, B, hB => by
    simp only [PlusCatalogue.readsAt] at hB
    rcases occAt_tensor0' hB with ⟨-, ⟨e, he, -, bp, hbp, -, hkd⟩⟩ | ⟨-, hB⟩
    · simp only [PlusCatalogue.legTag, leavesFrom, List.mem_singleton] at he
      subst he
      simp only [leafPorts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hbp
      rcases hbp with rfl | rfl <;>
        · rw [portOccs_leaf (hv a (by simp)) hQ] at hkd; simp at hkd
    · exact not_occAt_readsAt i hQ hL v (fun b hb => hv b (by simp [hb])) (off + 1) _ hB

/-- **A local tensor with its legs carries no occurrence of a node of nonempty word.** -/
theorem not_occAt_wrapOcc (i : ℕ) (k : Fin P.R.signature.coupons) (u v : Word) (hu : ∀ a ∈ u, a ∈ Cat.letters)
    (hv : ∀ a ∈ v, a ∈ Cat.letters) {Q : ℕ} (hQ : Q < Cat.n0 ws)
    (hL : 0 < ((Cat.plusProgram ws).word Q).length) (B : OccBlock) :
    ¬ OccAt (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) k u v) Q B := by
  intro hB
  rcases occAt_comp0' hB with ⟨-, hB⟩ | ⟨-, hB⟩
  · exact not_occAt_readsAt ws i hQ hL u hu 0 _ hB
  · rcases occAt_comp0' hB with ⟨-, ⟨e, he, -, bp, hbp, -⟩⟩ | ⟨-, hB⟩
    · simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp [leafPorts] at hbp
    · exact not_occAt_readsAt ws i hQ hL v hv _ _ hB

end Legs

/-! ## The step of a box -/

section Box

variable {K : RecordKit} {L : ℕ → Option (List Item × List Item)} (banks : List ℕ) (base₀ : ℕ)

/-- **The completed map of a box is simulated by the box**: the legs of the source of the map are new letters, and
neither carries an occurrence of a node of nonempty word. -/
theorem boxStep_sim (R Lo : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) {kA kB : Fin P.R.signature.coupons}
    (hkA : Cat.fixed tag (legWord r.program (bankNodes banks base₀ R Lo)) (legWord r.program g) = some kA)
    (hkB : Cat.fixed t (legWord r.program []) (legWord r.program g) = some kB) (GO GB : ℕ → Prop)
    (hG : ∀ q, (GO q ∨ GB q) → q < r.program.length ∧
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length) :
    ∃ (A Bx : CExpr P.R.signature) (back : ℕ × ℕ → ℕ × ℕ) (NA NB : ℕ × ℕ → Prop) (bB bF : ℕ → OccBlock → OccBlock),
      EL Cat K L (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2.map = some A ∧
      EL Cat K L (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2.node = some Bx ∧
      RunSim (Cat.plusProgram r.program) A Bx back NA NB ∧
      OccSim (Cat.plusProgram r.program) A Bx back NA NB (Cat.flatAddr r.program) GO GB bB bF ∧
      (∀ vb ∈ runSrc (Cat.plusProgram r.program) A 0, NA vb.1) ∧
      (∀ vb ∈ runTgt (Cat.plusProgram r.program) A 0, ¬ NA vb.1) ∧
      (∀ vb ∈ runTgt (Cat.plusProgram r.program) Bx 0, ¬ NB vb.1) := by
  set ws := r.program
  set W := Cat.plusProgram ws
  set u := Cat.flatW (legWord ws (bankNodes banks base₀ R Lo))
  set v := Cat.flatW (legWord ws g)
  have e1 : (boxStep banks base₀ R Lo tag t g r).1 =
      r.pushExprs ([] ++ ENode.fixedMap tag (bankNodes banks base₀ R Lo) g :: [.fixed t [] g]) := rfl
  have e1' : (boxStep banks base₀ R Lo tag t g r).1 =
      r.pushExprs ([ENode.fixedMap tag (bankNodes banks base₀ R Lo) g] ++ ENode.fixed t [] g :: []) := rfl
  have hA : EL Cat K L (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2.map =
      some (Cat.wrapOcc ws (Cat.legTag ws r.exprs.length 0) kA u v) := by
    rw [show (boxStep banks base₀ R Lo tag t g r).2.map = r.exprs.length + ([] : List ENode).length from rfl, e1,
      EL_push_mid]
    simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, List.length_nil, Nat.add_zero]
    rw [show Cat.fixed tag (legWord r.program (bankNodes banks base₀ R Lo)) (legWord r.program g) = some kA from hkA,
      Option.map_some]
  have hB : EL Cat K L (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2.node =
      some (Cat.wrapOcc ws (Cat.legTag ws (r.exprs.length + 1) 0) kB [] v) := by
    rw [show (boxStep banks base₀ R Lo tag t g r).2.node =
      r.exprs.length + [ENode.fixedMap tag (bankNodes banks base₀ R Lo) g].length from rfl, e1', EL_push_mid,
      nodePlus_box K L _ _ t g kB hkB]
    rfl
  have hwA := Cat.fixed_words _ _ _ _ hkA
  have hwB := Cat.fixed_words _ _ _ _ hkB
  have hu : ∀ a ∈ u, a ∈ Cat.letters := PlusCatalogue.flatW_listed _
  have hv : ∀ a ∈ v, a ∈ Cat.letters := PlusCatalogue.flatW_listed _
  have hlu : (P.R.signature.input kA).length = u.length := by rw [hwA.1]; simp [u, PlusCatalogue.flatW]
  have hlv : (P.R.signature.output kA).length = v.length := by rw [hwA.2]; simp [v, PlusCatalogue.flatW]
  have hin : (P.R.signature.input kB).length = 0 := by rw [hwB.1]; simp [legWord]
  have hout : (P.R.signature.output kA).length = (P.R.signature.output kB).length := by rw [hwA.2, hwB.2]
  have hE : ∀ x, ¬ LetterAt W (CExpr.identity (S := P.R.signature) (Cat.emptyAddr ws, false)) 0 x := by
    rintro x ⟨e, he, -, h⟩
    simp only [leavesFrom, List.mem_singleton] at he
    subst he
    simp [runSrc, runTgt, lettersAt, portWordAt, W, Cat.word_emptyAddr ws] at h
  obtain ⟨back, NA, NB, hR, hsrc, htA, htB⟩ := RunSim.box (W := W)
    (RA₀ := Cat.readsAt ws (Cat.legTag ws r.exprs.length 0) 0 u)
    (RB₀ := CExpr.identity (Cat.emptyAddr ws, false)) (RA := Cat.readsAt ws (Cat.legTag ws r.exprs.length 0) u.length v)
    (RB := Cat.readsAt ws (Cat.legTag ws (r.exprs.length + 1) 0) 0 v) kA kB hin hout (eraseL_readsAt ws _ _ v _ _)
    hE (fun x y ⟨φ, h⟩ => h)
    (by simp [runSrc, lettersAt, portWordAt, W, Cat.word_emptyAddr ws])
    (by simp [runTgt, lettersAt, portWordAt, W, Cat.word_emptyAddr ws])
    (by rw [length_runTgt_readsAt ws _ u hu, hlu]) (by rw [length_runSrc_readsAt ws _ v hv, hlv])
  refine ⟨_, _, back, NA, NB, fun _ => id, fun _ => id, hA, hB, hR, ?_, hsrc, htA, htB⟩
  refine OccSim.none _ _ _ _ _ _ _ _ (fun q hq β hβ => ?_) (fun q hq β hβ => ?_)
  · obtain ⟨hq1, hq2⟩ := hG q hq
    exact not_occAt_wrapOcc ws _ kA u v hu hv (Cat.flatAddr_lt ws q hq1) hq2 β hβ
  · obtain ⟨hq1, hq2⟩ := hG q hq
    exact not_occAt_wrapOcc ws _ kB [] v (by simp) hv (Cat.flatAddr_lt ws q hq1) hq2 β hβ

end Box

end SymPlGH.Paper.Section14Record
