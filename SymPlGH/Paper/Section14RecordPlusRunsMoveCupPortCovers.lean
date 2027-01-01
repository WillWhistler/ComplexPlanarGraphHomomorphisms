module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSubChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseMove

/-!
# The covers of the ports of a chain of cups, letter by letter (Lemma 14.8)

The ports of a chain of placed cups carry the occurrences of the old nodes as blocks at sides or at old letters
(`Record.PortCoverB`); with the letters of the diagram on the runs of those sides (`Record.SlotLinked`), they carry
them as old occurrences on the runs of the old letters (`Record.PortCover`, `portCover_of_portCoverB`). The cover
passes to the dual ports, read backwards (`portCover_dual`), and to a concatenation of the ports (`portCover_cat`).
A shared leaf has no occurrence in the ports of a placed cup whose ports are covered (`portCover_noOcc`,
`occLetter_cupStepM_port`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Covers

variable {r : Record} {ws' : WordProgram} {q : ℕ}

/-- **Blocks at sides on the runs of the letters cover the ports letter by letter.** -/
theorem portCover_of_portCoverB (hq : q < r.program.length) {W : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)}
    {T : List WPos} (hB : Record.PortCoverB Cat K r ws' q W S T) (hL : Record.SlotLinked Cat K r S T) :
    Record.PortCover Cat K r ws' q W T := by
  intro L w R hW kd hk p hp
  rcases hB (by omega) L w R hW kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f, X, hX, hT⟩
  · have hj := hS p hp
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hj
    rw [hL.1] at hlt
    refine ⟨_, _, (wOcc_side_iff (Cat := Cat) (K := K) r q p κ c _).mpr ⟨hp, sd, hs, rfl⟩,
      List.getElem?_eq_getElem hlt, hL.2 _ _ _ _ _ hj (List.getElem?_eq_getElem hlt)⟩
  · exact ⟨WPos.content f (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) X p), _,
      ⟨hX.1, (occLetter_iff _ _ _ _ _).mpr ⟨by rw [itemLen_eq_qLen hq] at hp; exact hp, X, hX.2, rfl⟩⟩,
      hT p hp, Relation.EqvGen.refl _⟩

/-- **The cover of the dual ports, read backwards.** -/
theorem portCover_dual (hqlen : Cat.qLen ws' (Cat.flatAddr ws' q) = Record.itemLen Cat r q) {W : List (ℕ × Bool)}
    {T : List WPos} (h : Record.PortCover Cat K r ws' q W T) (hT : T.length = Cat.pLen ws' W) :
    Record.PortCover Cat K r ws' q (dualPorts W) T.reverse := by
  intro Ld w' Rd hW kd hk p hp
  obtain ⟨L₀, w₀, R₀, rfl, rfl, rfl⟩ := dualPorts_split hW
  have hd : dualP (dualP w₀) = w₀ := by unfold dualP; simp
  have hk₀ := flipK_mem Cat ws' hk
  rw [hd] at hk₀
  obtain ⟨y, t, hy, ht, hl⟩ := h L₀ w₀ R₀ rfl _ hk₀ p hp
  refine ⟨y, t, hy, ?_, hl⟩
  have hle := occ_le Cat ws' hk
  have hpl : Cat.plen ws' (dualP w₀) = Cat.plen ws' w₀ := plen_dualP Cat ws' w₀
  have hlenT : T.length = Cat.pLen ws' L₀ + Cat.plen ws' w₀ + Cat.pLen ws' R₀ := by
    rw [hT]; simp [PlusCatalogue.pLen]; omega
  have hR : Cat.pLen ws' (dualPorts R₀) = Cat.pLen ws' R₀ := pLen_dualPorts Cat ws' R₀
  rw [hqlen] at hle
  have hidx : Cat.pLen ws' (dualPorts R₀) + Cat.occPos ws' (Cat.flatAddr ws' q) kd p < T.length := by
    rw [hR, hlenT]
    unfold PlusCatalogue.occPos
    rw [hqlen]
    split <;> omega
  rw [List.getElem?_reverse hidx, ← ht]
  congr 1
  rw [hR, hlenT]
  unfold PlusCatalogue.occPos PlusCatalogue.flipK
  rw [hqlen, hpl]
  cases hb : kd.2 <;> simp <;> omega

/-- **The cover of a port whose occurrences are those of a concatenation of covered ports.** -/
theorem portCover_cat (hqlen : Cat.qLen ws' (Cat.flatAddr ws' q) = Record.itemLen Cat r q)
    {W : List (ℕ × Bool)} {y : ℕ × Bool} {T : List WPos}
    (hcat : ∀ kd ∈ portOccs (Cat.plusProgram ws') (Cat.flatAddr ws' q) y, ∃ L₀ w R₀ kd', W = L₀ ++ w :: R₀ ∧
      kd' ∈ portOccs (Cat.plusProgram ws') (Cat.flatAddr ws' q) w ∧ kd = (Cat.pLen ws' L₀ + kd'.1, kd'.2))
    (h : Record.PortCover Cat K r ws' q W T) : Record.PortCover Cat K r ws' q [y] T := by
  intro L w R hW kd hk p hp
  obtain ⟨rfl, rfl, rfl⟩ : L = [] ∧ w = y ∧ R = [] := by
    cases L with
    | nil => simp only [List.nil_append, List.cons.injEq] at hW; exact ⟨rfl, hW.1.symm, hW.2.symm⟩
    | cons a L => simp at hW
  obtain ⟨L₀, w₀, R₀, kd', hW', hk', rfl⟩ := hcat kd hk
  obtain ⟨yy, t, hy, ht, hl⟩ := h L₀ w₀ R₀ hW' kd' hk' p hp
  refine ⟨yy, t, hy, ?_, hl⟩
  rw [← ht]
  congr 1
  unfold PlusCatalogue.occPos
  simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add]
  rw [hqlen]
  split <;> omega

/-- **A node with no old occurrence has no occurrence in covered ports.** -/
theorem portCover_noOcc {W : List (ℕ × Bool)} {T : List WPos} (h : Record.PortCover Cat K r ws' q W T)
    (hno : ∀ p y, ¬ Record.WOcc Cat K r q p y) {p : ℕ} (hp : p < Record.itemLen Cat r q) {w : ℕ × Bool}
    (hw : w ∈ W) {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws') (Cat.flatAddr ws' q) w) : False := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hw
  obtain ⟨y, -, hy, -, -⟩ := h L w R rfl kd hk p hp
  exact hno p y hy

end Covers

/-- **The letters of the target of a face stand on the runs of its reading.** -/
theorem slotLinked_reading {r : Record} {f : ℕ} (hf : f < r.faces.length)
    (hlen : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length =
      (Record.readingSlots Cat r f).length) :
    Record.SlotLinked Cat K r (Record.readingSlots Cat r f) ((Record.tgtF Cat K r f).map (WPos.content f)) := by
  refine ⟨by simp [Record.tgtF, hlen], fun j κ c k w hS hT => ?_⟩
  rw [List.getElem?_map] at hT
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hT
  unfold Record.tgtF at hx
  rw [List.getElem?_map] at hx
  obtain ⟨⟨x', b⟩, hx', rfl⟩ := Option.map_eq_some_iff.mp hx
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hf, j, b, hx', hS⟩)

theorem slotLinked_drop_take {r : Record} {S : List (ℕ × ℕ × ℕ)} {T : List WPos}
    (h : Record.SlotLinked Cat K r S T) (u L : ℕ) :
    Record.SlotLinked Cat K r ((S.drop u).take L) ((T.drop u).take L) := by
  refine ⟨by simp [h.1], fun j κ c k w hS hT => ?_⟩
  simp only [List.getElem?_take, List.getElem?_drop] at hS hT
  split_ifs at hS hT
  exact h.2 _ _ _ _ _ hS hT

/-- **The ports of the leaves of an identity on ports** are the ports, or the empty port. -/
theorem leafPorts_idPorts (ws : WordProgram) (W : WordProgram) : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    ∀ e ∈ leavesFrom (Cat.idPorts ws ps) o, ∀ bp ∈ leafPorts W e.2, bp.2 ∈ ps ∨ bp.2 = (Cat.emptyAddr ws, false)
  | [], o, e, he, bp, hbp => by
    simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_singleton] at he
    subst he
    simp only [leafPorts, List.mem_singleton] at hbp
    subst hbp
    exact .inr rfl
  | [p], o, e, he, bp, hbp => by
    simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_singleton] at he
    subst he
    simp only [leafPorts, List.mem_singleton] at hbp
    subst hbp
    exact .inl List.mem_cons_self
  | p :: q :: ps, o, e, he, bp, hbp => by
    simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_append, List.mem_singleton] at he
    rcases he with rfl | he
    · simp only [leafPorts, List.mem_singleton] at hbp
      subst hbp
      exact .inl List.mem_cons_self
    · rcases leafPorts_idPorts ws W (q :: ps) _ e he bp hbp with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h

/-- **An occurrence letter in a placed cup lies in one of its ports.** -/
theorem occLetter_cupStepM_port {ws : WordProgram} {A B : List (ℕ × Bool)} {y : ℕ × Bool} {i p : ℕ}
    (hi : i < ws.length) {x : ℕ × ℕ}
    (h : OccLetter (Cat.plusProgram ws) (Cat.cupStepM ws A y B) (Cat.flatAddr ws i) p x) :
    ∃ w ∈ A ++ y :: B, ∃ kd, kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws i) w := by
  obtain ⟨-, e, he, bp, hbp, kd, hkd, -⟩ := h
  simp only [PlusCatalogue.cupStepM, leavesFrom, List.mem_append] at he
  rcases he with he | he | he
  · rcases leafPorts_idPorts ws _ A _ e he bp hbp with h | h
    · exact ⟨bp.2, List.mem_append_left _ h, kd, hkd⟩
    · rw [h, portOccs_emptyAddr ws hi] at hkd; simp at hkd
  · simp only [List.mem_singleton] at he
    subst he
    simp only [leafPorts, List.mem_singleton] at hbp
    subst hbp
    exact ⟨y, by simp, kd, hkd⟩
  · rcases leafPorts_idPorts ws _ B _ e he bp hbp with h | h
    · exact ⟨bp.2, by simp [h], kd, hkd⟩
    · rw [h, portOccs_emptyAddr ws hi] at hkd; simp at hkd

end SymPlGH.Paper.Section14Record
