module

public import SymPlGH.Paper.Section14RecordPlusRunsSimRotSidePair
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFresh

/-!
# The zigzag of a string of ports, simulated by its identity

The zigzag of the ports `D` (Lemma 14.39, `A rotation, and the stored forms`) is the cup of `D` beside
the identity of `D`, the identities of `D`, `D^∨` and `D` beside each other, and the identity of `D` beside the cap of
`D` (`PlusCatalogue.zigzag`). Its runs and its occurrences are simulated by those of the identity of `D`
(`zigzag_sim`), no letter new.

Each letter of the zigzag lies on one strand, the strand `i` reading the letter `i` of the string of `D`
(`PlusCatalogue.zigCls`): the letter `i` of the source, of each identity of `D`, and of the target; the letters at the
positions `i` and `2L - 1 - i` of the target of the cup; the letter at the position `L - 1 - i` of the identity of
`D^∨`; the letters at the positions `L - 1 - i` and `L + i` of the source of the cap, `L` the number of letters of `D`.
Joined letters lie on one strand (`zig_cls_join`), and every letter lies on the run of the letter of its strand in the
source (`zig_anchor`). An occurrence of a node is chained, through the bands at the two composites and the bands of
the cup and of the cap, to an occurrence at the source (`zig_reach`); the occurrences of one strand at the source and
at the target are chained (`zig_strand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Defs

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The zigzag of the ports `D`**: the cup of `D` beside the identity of `D`; the identities of `D`, `D^∨`, `D`;
the identity of `D` beside the cap of `D`. -/
def PlusCatalogue.zigzag (D : List (ℕ × Bool)) : CExpr P.R.signature :=
  .comp (.tensor (Cat.cupPorts ws D) (Cat.idPorts ws D))
    (.comp (.tensor (Cat.idPorts ws D) (.tensor (Cat.idPorts ws (dualPorts D)) (Cat.idPorts ws D)))
      (.tensor (Cat.idPorts ws D) (Cat.capPorts ws D)))

/-- The first layer of the zigzag. -/
def PlusCatalogue.zigA (D : List (ℕ × Bool)) : CExpr P.R.signature := .tensor (Cat.cupPorts ws D) (Cat.idPorts ws D)

/-- The middle layer of the zigzag. -/
def PlusCatalogue.zigB (D : List (ℕ × Bool)) : CExpr P.R.signature :=
  .tensor (Cat.idPorts ws D) (.tensor (Cat.idPorts ws (dualPorts D)) (Cat.idPorts ws D))

/-- The last layer of the zigzag. -/
def PlusCatalogue.zigC (D : List (ℕ × Bool)) : CExpr P.R.signature := .tensor (Cat.idPorts ws D) (Cat.capPorts ws D)

/-- The first leaf of the identity of `D` beside the cup. -/
def PlusCatalogue.zigO1 (D : List (ℕ × Bool)) : ℕ := leafCount (Cat.cupPorts ws D)

/-- The first leaf of the middle layer. -/
def PlusCatalogue.zigO2 (D : List (ℕ × Bool)) : ℕ := Cat.zigO1 ws D + leafCount (Cat.idPorts ws D)

/-- The first leaf of the identity of `D^∨`. -/
def PlusCatalogue.zigO3 (D : List (ℕ × Bool)) : ℕ := Cat.zigO2 ws D + leafCount (Cat.idPorts ws D)

/-- The first leaf of the last identity of `D` of the middle layer. -/
def PlusCatalogue.zigO4 (D : List (ℕ × Bool)) : ℕ := Cat.zigO3 ws D + leafCount (Cat.idPorts ws (dualPorts D))

/-- The first leaf of the last layer. -/
def PlusCatalogue.zigO5 (D : List (ℕ × Bool)) : ℕ := Cat.zigO4 ws D + leafCount (Cat.idPorts ws D)

/-- The first leaf of the cap. -/
def PlusCatalogue.zigO6 (D : List (ℕ × Bool)) : ℕ := Cat.zigO5 ws D + leafCount (Cat.idPorts ws D)

/-- **The strand of a letter of the zigzag**: the position in the string of `D` of the letter it reads. -/
def PlusCatalogue.zigCls (D : List (ℕ × Bool)) (u : ℕ × ℕ) : ℕ :=
  if u.1 < Cat.zigO1 ws D then Cat.cupCls ws D 0 u
  else if u.1 < Cat.zigO2 ws D then (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO1 ws D)).idxOf u
  else if u.1 < Cat.zigO3 ws D then (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO2 ws D)).idxOf u
  else if u.1 < Cat.zigO4 ws D then
    Cat.pLen ws D - 1 - (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts D)) (Cat.zigO3 ws D)).idxOf u
  else if u.1 < Cat.zigO5 ws D then (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO4 ws D)).idxOf u
  else if u.1 < Cat.zigO6 ws D then (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO5 ws D)).idxOf u
  else Cat.pLen ws D - 1 - Cat.capCls ws D (Cat.zigO6 ws D) u

/-- **The letter of the identity of `D` that a letter of the zigzag goes back to**: the letter of its strand. -/
def PlusCatalogue.zigBack (D : List (ℕ × Bool)) (u : ℕ × ℕ) : ℕ × ℕ :=
  (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) 0).getD (Cat.zigCls ws D u) (0, 0)

/-- The letter of the strand `i` in the source of the zigzag. -/
def PlusCatalogue.zigAnc (D : List (ℕ × Bool)) (i : ℕ) : ℕ × ℕ :=
  (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO1 ws D)).getD i (0, 0)

end Defs

section Shape

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {D : List (ℕ × Bool)}

theorem zigzag_eq : Cat.zigzag ws D = .comp (Cat.zigA ws D) (.comp (Cat.zigB ws D) (Cat.zigC ws D)) := rfl

theorem zigO_chain : Cat.zigO1 ws D ≤ Cat.zigO2 ws D ∧ Cat.zigO2 ws D ≤ Cat.zigO3 ws D ∧
    Cat.zigO3 ws D ≤ Cat.zigO4 ws D ∧ Cat.zigO4 ws D ≤ Cat.zigO5 ws D ∧ Cat.zigO5 ws D ≤ Cat.zigO6 ws D := by
  unfold PlusCatalogue.zigO6 PlusCatalogue.zigO5 PlusCatalogue.zigO4 PlusCatalogue.zigO3 PlusCatalogue.zigO2
  omega

theorem lc_zigA : leafCount (Cat.zigA ws D) = Cat.zigO2 ws D := rfl

theorem lc_zigB : Cat.zigO2 ws D + leafCount (Cat.zigB ws D) = Cat.zigO5 ws D := by
  unfold PlusCatalogue.zigO5 PlusCatalogue.zigO4 PlusCatalogue.zigO3
  simp only [PlusCatalogue.zigB, leafCount]
  omega

theorem zigCls_cu {u : ℕ × ℕ} (h : u.1 < Cat.zigO1 ws D) : Cat.zigCls ws D u = Cat.cupCls ws D 0 u := by
  unfold PlusCatalogue.zigCls; rw [ite_t h]

theorem zigCls_s {u : ℕ × ℕ} (h1 : Cat.zigO1 ws D ≤ u.1) (h2 : u.1 < Cat.zigO2 ws D) :
    Cat.zigCls ws D u = (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO1 ws D)).idxOf u := by
  unfold PlusCatalogue.zigCls; rw [ite_f (by omega), ite_t h2]

theorem zigCls_l {u : ℕ × ℕ} (h1 : Cat.zigO2 ws D ≤ u.1) (h2 : u.1 < Cat.zigO3 ws D) :
    Cat.zigCls ws D u = (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO2 ws D)).idxOf u := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := zigO_chain Cat ws (D := D)
  unfold PlusCatalogue.zigCls; rw [ite_f (by omega), ite_f (by omega), ite_t h2]

theorem zigCls_v {u : ℕ × ℕ} (h1 : Cat.zigO3 ws D ≤ u.1) (h2 : u.1 < Cat.zigO4 ws D) :
    Cat.zigCls ws D u =
      Cat.pLen ws D - 1 - (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts D)) (Cat.zigO3 ws D)).idxOf u := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := zigO_chain Cat ws (D := D)
  unfold PlusCatalogue.zigCls; rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_t h2]

theorem zigCls_r {u : ℕ × ℕ} (h1 : Cat.zigO4 ws D ≤ u.1) (h2 : u.1 < Cat.zigO5 ws D) :
    Cat.zigCls ws D u = (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO4 ws D)).idxOf u := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := zigO_chain Cat ws (D := D)
  unfold PlusCatalogue.zigCls; rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_t h2]

theorem zigCls_t {u : ℕ × ℕ} (h1 : Cat.zigO5 ws D ≤ u.1) (h2 : u.1 < Cat.zigO6 ws D) :
    Cat.zigCls ws D u = (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO5 ws D)).idxOf u := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := zigO_chain Cat ws (D := D)
  unfold PlusCatalogue.zigCls
  rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_t h2]

theorem zigCls_ca {u : ℕ × ℕ} (h1 : Cat.zigO6 ws D ≤ u.1) :
    Cat.zigCls ws D u = Cat.pLen ws D - 1 - Cat.capCls ws D (Cat.zigO6 ws D) u := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := zigO_chain Cat ws (D := D)
  unfold PlusCatalogue.zigCls
  rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega)]

/-! ## The letters at the two composites -/

theorem len_idD (ps : List (ℕ × Bool)) (o : ℕ) :
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws ps) o).length = Cat.pLen ws ps := length_tgtL_idPorts' Cat ws _ _

theorem len_idDv (o : ℕ) :
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts D)) o).length = Cat.pLen ws D := by
  rw [length_tgtL_idPorts', pLen_dualPorts]

theorem tgt_zigA : tgtL (Cat.plusProgram ws) (Cat.zigA ws D) 0 =
    tgtL (Cat.plusProgram ws) (Cat.cupPorts ws D) 0 ++ tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO1 ws D) := by
  unfold PlusCatalogue.zigA PlusCatalogue.zigO1
  rw [tgtL_tensor, Nat.zero_add]

theorem src_zigA : srcLs (Cat.plusProgram ws) (Cat.zigA ws D) 0 =
    tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO1 ws D) := by
  unfold PlusCatalogue.zigA PlusCatalogue.zigO1
  rw [srcLs_tensor, Nat.zero_add, srcLs_idPorts]
  simp [srcLs, runSrc_cupPorts]

/-- The letters of the middle layer, at its source and at its target. -/
abbrev PlusCatalogue.zigMid (D : List (ℕ × Bool)) : List (ℕ × ℕ) :=
  tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO2 ws D) ++
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts D)) (Cat.zigO3 ws D) ++
      tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO4 ws D))

theorem src_zigB : srcLs (Cat.plusProgram ws) (Cat.zigB ws D) (Cat.zigO2 ws D) = Cat.zigMid ws D := by
  unfold PlusCatalogue.zigB PlusCatalogue.zigMid PlusCatalogue.zigO4 PlusCatalogue.zigO3
  rw [srcLs_tensor, srcLs_tensor, srcLs_idPorts, srcLs_idPorts, srcLs_idPorts]

theorem tgt_zigB : tgtL (Cat.plusProgram ws) (Cat.zigB ws D) (Cat.zigO2 ws D) = Cat.zigMid ws D := by
  unfold PlusCatalogue.zigB PlusCatalogue.zigMid PlusCatalogue.zigO4 PlusCatalogue.zigO3
  rw [tgtL_tensor, tgtL_tensor]

theorem src_zigC : srcLs (Cat.plusProgram ws) (Cat.zigC ws D) (Cat.zigO5 ws D) =
    tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO5 ws D) ++
      srcLs (Cat.plusProgram ws) (Cat.capPorts ws D) (Cat.zigO6 ws D) := by
  unfold PlusCatalogue.zigC PlusCatalogue.zigO6
  rw [srcLs_tensor, srcLs_idPorts]

theorem tgt_zigzag : tgtL (Cat.plusProgram ws) (Cat.zigzag ws D) 0 =
    tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO5 ws D) := by
  rw [zigzag_eq, tgtL_comp, tgtL_comp, Nat.zero_add, lc_zigA, lc_zigB]
  unfold PlusCatalogue.zigC
  rw [tgtL_tensor]
  simp [tgtL, runTgt_capPorts]

theorem src_zigzag : srcLs (Cat.plusProgram ws) (Cat.zigzag ws D) 0 =
    tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO1 ws D) := src_zigA Cat ws

theorem getA_cup {k : ℕ} (hk : k < 2 * Cat.pLen ws D) :
    (tgtL (Cat.plusProgram ws) (Cat.zigA ws D) 0)[k]? = (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws D) 0)[k]? := by
  rw [tgt_zigA, List.getElem?_append_left (by rw [length_tgtL_cupPorts]; exact hk)]

theorem getA_src (t : ℕ) :
    (tgtL (Cat.plusProgram ws) (Cat.zigA ws D) 0)[2 * Cat.pLen ws D + t]? =
      (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO1 ws D))[t]? := by
  rw [tgt_zigA, List.getElem?_append_right (by rw [length_tgtL_cupPorts]; omega), length_tgtL_cupPorts,
    Nat.add_sub_cancel_left]

theorem getM_l {t : ℕ} (ht : t < Cat.pLen ws D) :
    (Cat.zigMid ws D)[t]? = (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO2 ws D))[t]? := by
  rw [List.getElem?_append_left (by rw [len_idD]; exact ht)]

theorem getM_v {t : ℕ} (ht : t < Cat.pLen ws D) :
    (Cat.zigMid ws D)[Cat.pLen ws D + t]? =
      (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts D)) (Cat.zigO3 ws D))[t]? := by
  rw [List.getElem?_append_right (by rw [len_idD]; omega), len_idD, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [len_idDv]; exact ht)]

theorem getM_r (t : ℕ) :
    (Cat.zigMid ws D)[2 * Cat.pLen ws D + t]? =
      (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO4 ws D))[t]? := by
  rw [List.getElem?_append_right (by rw [len_idD]; omega), len_idD,
    List.getElem?_append_right (by rw [len_idDv]; omega), len_idDv]
  congr 1; omega

theorem getC_t {t : ℕ} (ht : t < Cat.pLen ws D) :
    (srcLs (Cat.plusProgram ws) (Cat.zigC ws D) (Cat.zigO5 ws D))[t]? =
      (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO5 ws D))[t]? := by
  rw [src_zigC, List.getElem?_append_left (by rw [len_idD]; exact ht)]

theorem getC_c (k : ℕ) :
    (srcLs (Cat.plusProgram ws) (Cat.zigC ws D) (Cat.zigO5 ws D))[Cat.pLen ws D + k]? =
      (srcLs (Cat.plusProgram ws) (Cat.capPorts ws D) (Cat.zigO6 ws D))[k]? := by
  rw [src_zigC, List.getElem?_append_right (by rw [len_idD]; omega), len_idD, Nat.add_sub_cancel_left]

theorem zig_jOut {k : ℕ} {a b : ℕ × ℕ} (ha : (tgtL (Cat.plusProgram ws) (Cat.zigA ws D) 0)[k]? = some a)
    (hb : (Cat.zigMid ws D)[k]? = some b) : LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 a b := by
  rw [zigzag_eq]
  exact linkedAt_zipL' Cat ws (f := Cat.zigA ws D) (g := .comp (Cat.zigB ws D) (Cat.zigC ws D)) (o := 0) ha
    (by rw [Nat.zero_add, lc_zigA]; exact (src_zigB Cat ws (D := D)) ▸ hb)

theorem zig_jIn {k : ℕ} {a b : ℕ × ℕ} (ha : (Cat.zigMid ws D)[k]? = some a)
    (hb : (srcLs (Cat.plusProgram ws) (Cat.zigC ws D) (Cat.zigO5 ws D))[k]? = some b) :
    LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 a b := by
  rw [zigzag_eq]
  refine LinkedAt.comp_right ?_
  rw [Nat.zero_add, lc_zigA]
  exact linkedAt_zipL' Cat ws (f := Cat.zigB ws D) (g := Cat.zigC ws D) (o := Cat.zigO2 ws D)
    ((tgt_zigB Cat ws (D := D)) ▸ ha) (by rw [lc_zigB]; exact hb)

theorem zig_liftCU {a b : ℕ × ℕ} (h : LinkedAt (Cat.plusProgram ws) (Cat.cupPorts ws D) 0 a b) :
    LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 a b := by
  rw [zigzag_eq]; exact LinkedAt.comp_left (LinkedAt.tensor_left h)

theorem zig_liftCA {a b : ℕ × ℕ} (h : LinkedAt (Cat.plusProgram ws) (Cat.capPorts ws D) (Cat.zigO6 ws D) a b) :
    LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 a b := by
  rw [zigzag_eq]
  refine LinkedAt.comp_right ?_
  rw [Nat.zero_add, lc_zigA]
  refine LinkedAt.comp_right ?_
  rw [lc_zigB]
  exact LinkedAt.tensor_right h

theorem zig_letter_src {x : ℕ × ℕ} (h : LetterAt (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO1 ws D) x) :
    LetterAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 x := by
  rw [zigzag_eq]
  refine letterAt_comp.mpr (.inl ?_)
  exact (letterAt_tensor (f := Cat.cupPorts ws D) (g := Cat.idPorts ws D) (o := 0)).mpr
    (.inr (by rw [Nat.zero_add]; exact h))

/-- **The joins of the zigzag**: inside the cup, inside the cap, or at one of the two composites. -/
theorem zig_joins {u v : ℕ × ℕ} (h : JoinsAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 u v) :
    JoinsAt (Cat.plusProgram ws) (Cat.cupPorts ws D) 0 u v ∨
    JoinsAt (Cat.plusProgram ws) (Cat.capPorts ws D) (Cat.zigO6 ws D) u v ∨
    (∃ k : ℕ, (tgtL (Cat.plusProgram ws) (Cat.zigA ws D) 0)[k]? = some u ∧ (Cat.zigMid ws D)[k]? = some v) ∨
    (∃ k : ℕ, (Cat.zigMid ws D)[k]? = some u ∧
      (srcLs (Cat.plusProgram ws) (Cat.zigC ws D) (Cat.zigO5 ws D))[k]? = some v) := by
  obtain ⟨φ, h⟩ := h
  rw [zigzag_eq] at h
  simp only [RunJoins] at h
  rcases h with h | (h | h | ⟨k, a, b, hu, hv, -⟩) | ⟨k, a, b, hu, hv, -⟩
  · unfold PlusCatalogue.zigA at h
    simp only [RunJoins] at h
    rcases h with h | h
    · exact .inl ⟨φ, h⟩
    · exact absurd ⟨φ, h⟩ ((passPiece_idPorts Cat ws _ _).noJoin u v)
  · unfold PlusCatalogue.zigB at h
    simp only [RunJoins] at h
    rcases h with h | h | h <;> exact absurd ⟨φ, h⟩ ((passPiece_idPorts Cat ws _ _).noJoin u v)
  · rw [Nat.zero_add, lc_zigA, lc_zigB] at h
    unfold PlusCatalogue.zigC at h
    simp only [RunJoins] at h
    rcases h with h | h
    · exact absurd ⟨φ, h⟩ ((passPiece_idPorts Cat ws _ _).noJoin u v)
    · exact .inr (.inl ⟨φ, h⟩)
  · refine .inr (.inr (.inr ⟨k, ?_, ?_⟩))
    · have := runTgt_getElem?_fst Cat ws hu
      rw [Nat.zero_add, lc_zigA, tgt_zigB] at this; exact this
    · have := runSrc_getElem?_fst Cat ws hv
      rw [Nat.zero_add, lc_zigA, lc_zigB] at this; exact this
  · refine .inr (.inr (.inl ⟨k, runTgt_getElem?_fst Cat ws hu, ?_⟩))
    have := runSrc_getElem?_fst Cat ws hv
    rw [Nat.zero_add, lc_zigA] at this
    rw [← src_zigB Cat ws]; exact this

end Shape

section Strands

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {D : List (ℕ × Bool)}

theorem cupCls_lt' {u : ℕ × ℕ} (h : LetterAt (Cat.plusProgram ws) (Cat.cupPorts ws D) 0 u) :
    Cat.cupCls ws D 0 u < Cat.pLen ws D := by
  obtain ⟨k, u', hk, hl⟩ := cupPorts_cover Cat ws D 0 u h
  have hk' := (List.getElem?_eq_some_iff.mp hk).1
  rw [length_tgtL_cupPorts] at hk'
  rw [cupCls_linked Cat ws D 0 hl, cupCls_tgt Cat ws D 0 k u' hk]
  omega

theorem capCls_lt' {o : ℕ} {u : ℕ × ℕ} (h : LetterAt (Cat.plusProgram ws) (Cat.capPorts ws D) o u) :
    Cat.capCls ws D o u < Cat.pLen ws D ∧ 0 < Cat.pLen ws D := by
  obtain ⟨k, u', hk, hl⟩ := capPorts_cover Cat ws D o u h
  have hk' := (List.getElem?_eq_some_iff.mp hk).1
  rw [length_srcLs_capPorts] at hk'
  rw [capCls_linked Cat ws D o hl, capCls_src Cat ws D o k u' hk]
  omega

theorem getElem?_ex {l : List (ℕ × ℕ)} {t : ℕ} (h : t < l.length) : ∃ a, l[t]? = some a :=
  ⟨_, List.getElem?_eq_getElem h⟩

/-- **Joined letters of the zigzag lie on one strand.** -/
theorem zig_cls_join {u v : ℕ × ℕ} (h : JoinsAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 u v) :
    Cat.zigCls ws D u = Cat.zigCls ws D v ∧ Cat.zigCls ws D u < Cat.pLen ws D := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := zigO_chain Cat ws (D := D)
  have hO1 : Cat.zigO1 ws D = leafCount (Cat.cupPorts ws D) := rfl
  have hO3 : Cat.zigO3 ws D = Cat.zigO2 ws D + leafCount (Cat.idPorts ws D) := rfl
  have hO4 : Cat.zigO4 ws D = Cat.zigO3 ws D + leafCount (Cat.idPorts ws (dualPorts D)) := rfl
  have hO5 : Cat.zigO5 ws D = Cat.zigO4 ws D + leafCount (Cat.idPorts ws D) := rfl
  have hO6 : Cat.zigO6 ws D = Cat.zigO5 ws D + leafCount (Cat.idPorts ws D) := rfl
  have hO2 : Cat.zigO2 ws D = Cat.zigO1 ws D + leafCount (Cat.idPorts ws D) := rfl
  have nd := fun (ps : List (ℕ × Bool)) (o : ℕ) => (passPiece_idPorts Cat ws ps o).nodup
  rcases zig_joins Cat ws h with h | h | ⟨k, hu, hv⟩ | ⟨k, hu, hv⟩
  · have hr := joinsAt_range _ _ h
    have hl := cupCls_lt' Cat ws (joinsAt_fst_letter _ _ _ h)
    rw [zigCls_cu Cat ws (by omega), zigCls_cu Cat ws (by omega)]
    exact ⟨cupCls_join Cat ws D 0 u v h, hl⟩
  · have hr := joinsAt_range _ _ h
    obtain ⟨hl, hL0⟩ := capCls_lt' Cat ws (joinsAt_fst_letter _ _ _ h)
    have e := capCls_join Cat ws D _ u v h
    rw [zigCls_ca Cat ws hr.1.1, zigCls_ca Cat ws hr.2.1, e]
    exact ⟨rfl, by omega⟩
  · by_cases hk : k < 2 * Cat.pLen ws D
    · rw [getA_cup Cat ws hk] at hu
      have hru := tgtL_cupPorts_range Cat ws _ _ (List.mem_of_getElem? hu)
      rw [zigCls_cu Cat ws (by omega), cupCls_tgt Cat ws D 0 k u hu]
      by_cases hk1 : k < Cat.pLen ws D
      · rw [getM_l Cat ws hk1] at hv
        have hrv := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hv)
        rw [zigCls_l Cat ws hrv.1 (by omega), idxOf_eq_of_getElem? (nd _ _) hv]
        constructor <;> omega
      · obtain ⟨t, rfl⟩ : ∃ t, k = Cat.pLen ws D + t := ⟨k - Cat.pLen ws D, by omega⟩
        rw [getM_v Cat ws (by omega)] at hv
        have hrv := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hv)
        rw [zigCls_v Cat ws hrv.1 (by omega), idxOf_eq_of_getElem? (nd _ _) hv]
        constructor <;> omega
    · obtain ⟨t, rfl⟩ : ∃ t, k = 2 * Cat.pLen ws D + t := ⟨k - 2 * Cat.pLen ws D, by omega⟩
      rw [getA_src] at hu
      rw [getM_r] at hv
      have hru := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hu)
      have hrv := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hv)
      have ht := (List.getElem?_eq_some_iff.mp hu).1
      rw [len_idD] at ht
      rw [zigCls_s Cat ws hru.1 (by omega), idxOf_eq_of_getElem? (nd _ _) hu,
        zigCls_r Cat ws hrv.1 (by omega), idxOf_eq_of_getElem? (nd _ _) hv]
      exact ⟨rfl, ht⟩
  · by_cases hk1 : k < Cat.pLen ws D
    · rw [getM_l Cat ws hk1] at hu
      rw [getC_t Cat ws hk1] at hv
      have hru := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hu)
      have hrv := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hv)
      rw [zigCls_l Cat ws hru.1 (by omega), idxOf_eq_of_getElem? (nd _ _) hu,
        zigCls_t Cat ws hrv.1 (by omega), idxOf_eq_of_getElem? (nd _ _) hv]
      exact ⟨rfl, hk1⟩
    obtain ⟨t, rfl⟩ : ∃ t, k = Cat.pLen ws D + t := ⟨k - Cat.pLen ws D, by omega⟩
    rw [getC_c] at hv
    have hrv := srcLs_lt Cat ws _ (List.mem_of_getElem? hv)
    have hkv := (List.getElem?_eq_some_iff.mp hv).1
    rw [length_srcLs_capPorts] at hkv
    rw [zigCls_ca Cat ws hrv.1, capCls_src Cat ws D _ t v hv]
    by_cases ht : t < Cat.pLen ws D
    · rw [getM_v Cat ws ht] at hu
      have hru := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hu)
      rw [zigCls_v Cat ws hru.1 (by omega), idxOf_eq_of_getElem? (nd _ _) hu]
      constructor <;> omega
    · obtain ⟨s, rfl⟩ : ∃ s, t = Cat.pLen ws D + s := ⟨t - Cat.pLen ws D, by omega⟩
      rw [show Cat.pLen ws D + (Cat.pLen ws D + s) = 2 * Cat.pLen ws D + s by omega, getM_r] at hu
      have hru := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hu)
      rw [zigCls_r Cat ws hru.1 (by omega), idxOf_eq_of_getElem? (nd _ _) hu]
      constructor <;> omega

/-- **Letters on one run of the zigzag lie on one strand.** -/
theorem zig_cls_linked {u v : ℕ × ℕ} (h : LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 u v) :
    Cat.zigCls ws D u = Cat.zigCls ws D v := by
  induction h with
  | rel a b hab => exact (zig_cls_join Cat ws hab).1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Every letter of the zigzag lies on the run of the letter of its strand in the source.** -/
theorem zig_anchor {u : ℕ × ℕ} (hu : LetterAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 u) :
    Cat.zigCls ws D u < Cat.pLen ws D ∧
      LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 u (Cat.zigAnc ws D (Cat.zigCls ws D u)) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := zigO_chain Cat ws (D := D)
  have hO1 : Cat.zigO1 ws D = leafCount (Cat.cupPorts ws D) := rfl
  have hO2 : Cat.zigO2 ws D = Cat.zigO1 ws D + leafCount (Cat.idPorts ws D) := rfl
  have hO3 : Cat.zigO3 ws D = Cat.zigO2 ws D + leafCount (Cat.idPorts ws D) := rfl
  have hO4 : Cat.zigO4 ws D = Cat.zigO3 ws D + leafCount (Cat.idPorts ws (dualPorts D)) := rfl
  have hO5 : Cat.zigO5 ws D = Cat.zigO4 ws D + leafCount (Cat.idPorts ws D) := rfl
  have hO6 : Cat.zigO6 ws D = Cat.zigO5 ws D + leafCount (Cat.idPorts ws D) := rfl
  have nd := fun (ps : List (ℕ × Bool)) (o : ℕ) => (passPiece_idPorts Cat ws ps o).nodup
  have lCU : (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws D) 0).length = 2 * Cat.pLen ws D := length_tgtL_cupPorts Cat ws _ _
  have lCA : (srcLs (Cat.plusProgram ws) (Cat.capPorts ws D) (Cat.zigO6 ws D)).length = 2 * Cat.pLen ws D :=
    length_srcLs_capPorts Cat ws _ _
  have getS : ∀ t < Cat.pLen ws D, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO1 ws D))[t]? =
      some (Cat.zigAnc ws D t) := fun t ht => by
    unfold PlusCatalogue.zigAnc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [len_idD]; exact ht)]; rfl
  have FR : ∀ t < Cat.pLen ws D, ∀ a, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO4 ws D))[t]? = some a →
      LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 a (Cat.zigAnc ws D t) := by
    intro t ht a ha
    have h1 : (tgtL (Cat.plusProgram ws) (Cat.zigA ws D) 0)[2 * Cat.pLen ws D + t]? = some (Cat.zigAnc ws D t) := by
      rw [getA_src]; exact getS t ht
    have h2 : (Cat.zigMid ws D)[2 * Cat.pLen ws D + t]? = some a := by rw [getM_r]; exact ha
    exact (zig_jOut Cat ws h1 h2).symm'
  have FCAhi : ∀ t < Cat.pLen ws D, ∀ b,
      (srcLs (Cat.plusProgram ws) (Cat.capPorts ws D) (Cat.zigO6 ws D))[Cat.pLen ws D + t]? = some b →
      LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 b (Cat.zigAnc ws D t) := by
    intro t ht b hb
    obtain ⟨a, ha⟩ := getElem?_ex (l := tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO4 ws D)) (t := t)
      (by rw [len_idD]; exact ht)
    have h1 : (Cat.zigMid ws D)[2 * Cat.pLen ws D + t]? = some a := by rw [getM_r]; exact ha
    have h2 : (srcLs (Cat.plusProgram ws) (Cat.zigC ws D) (Cat.zigO5 ws D))[2 * Cat.pLen ws D + t]? = some b := by
      rw [show 2 * Cat.pLen ws D + t = Cat.pLen ws D + (Cat.pLen ws D + t) by omega, getC_c]; exact hb
    exact (zig_jIn Cat ws h1 h2).symm'.trans' (FR t ht a ha)
  have FCA : ∀ k < 2 * Cat.pLen ws D, ∀ b,
      (srcLs (Cat.plusProgram ws) (Cat.capPorts ws D) (Cat.zigO6 ws D))[k]? = some b →
      LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 b
        (Cat.zigAnc ws D (Cat.pLen ws D - 1 - min k (2 * Cat.pLen ws D - 1 - k))) := by
    intro k hk b hb
    by_cases hk1 : k < Cat.pLen ws D
    · obtain ⟨b', hb'⟩ := getElem?_ex (l := srcLs (Cat.plusProgram ws) (Cat.capPorts ws D) (Cat.zigO6 ws D))
        (t := 2 * Cat.pLen ws D - 1 - k) (by rw [lCA]; omega)
      have l1 := zig_liftCA Cat ws (capPorts_link Cat ws D _ k b b' hb hb')
      have l2 := FCAhi (Cat.pLen ws D - 1 - k) (by omega) b'
        (by rw [show Cat.pLen ws D + (Cat.pLen ws D - 1 - k) = 2 * Cat.pLen ws D - 1 - k by omega]; exact hb')
      rw [show Cat.pLen ws D - 1 - min k (2 * Cat.pLen ws D - 1 - k) = Cat.pLen ws D - 1 - k by omega]
      exact l1.trans' l2
    · rw [show Cat.pLen ws D - 1 - min k (2 * Cat.pLen ws D - 1 - k) = k - Cat.pLen ws D by omega]
      exact FCAhi (k - Cat.pLen ws D) (by omega) b (by rw [show Cat.pLen ws D + (k - Cat.pLen ws D) = k by omega]; exact hb)
  have FV : ∀ t < Cat.pLen ws D, ∀ a,
      (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts D)) (Cat.zigO3 ws D))[t]? = some a →
      LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 a (Cat.zigAnc ws D (Cat.pLen ws D - 1 - t)) := by
    intro t ht a ha
    obtain ⟨b, hb⟩ := getElem?_ex (l := srcLs (Cat.plusProgram ws) (Cat.capPorts ws D) (Cat.zigO6 ws D)) (t := t)
      (by rw [lCA]; omega)
    have l1 := zig_jIn Cat ws (k := Cat.pLen ws D + t) (by rw [getM_v Cat ws ht]; exact ha) (by rw [getC_c]; exact hb)
    have l2 := FCA t (by omega) b hb
    rw [show min t (2 * Cat.pLen ws D - 1 - t) = t by omega] at l2
    exact l1.trans' l2
  have FCUhi : ∀ k < 2 * Cat.pLen ws D, Cat.pLen ws D ≤ k → ∀ c,
      (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws D) 0)[k]? = some c →
      LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 c (Cat.zigAnc ws D (min k (2 * Cat.pLen ws D - 1 - k))) := by
    intro k hk hk1 c hc
    obtain ⟨a, ha⟩ := getElem?_ex (l := tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts D)) (Cat.zigO3 ws D))
      (t := k - Cat.pLen ws D) (by rw [len_idDv]; omega)
    have l1 := zig_jOut Cat ws (k := k) (by rw [getA_cup Cat ws hk]; exact hc)
      (by rw [show k = Cat.pLen ws D + (k - Cat.pLen ws D) by omega, getM_v Cat ws (by omega)]; exact ha)
    have l2 := FV (k - Cat.pLen ws D) (by omega) a ha
    rw [show min k (2 * Cat.pLen ws D - 1 - k) = Cat.pLen ws D - 1 - (k - Cat.pLen ws D) by omega]
    exact l1.trans' l2
  have FCU : ∀ k < 2 * Cat.pLen ws D, ∀ c, (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws D) 0)[k]? = some c →
      LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 c (Cat.zigAnc ws D (min k (2 * Cat.pLen ws D - 1 - k))) := by
    intro k hk c hc
    by_cases hk1 : Cat.pLen ws D ≤ k
    · exact FCUhi k hk hk1 c hc
    · obtain ⟨c', hc'⟩ := getElem?_ex (l := tgtL (Cat.plusProgram ws) (Cat.cupPorts ws D) 0)
        (t := 2 * Cat.pLen ws D - 1 - k) (by rw [lCU]; omega)
      have l0 := zig_liftCU Cat ws (cupPorts_link Cat ws D 0 k c c' hc hc')
      have l1 := FCUhi (2 * Cat.pLen ws D - 1 - k) (by omega) (by omega) c' hc'
      rw [show min (2 * Cat.pLen ws D - 1 - k) (2 * Cat.pLen ws D - 1 - (2 * Cat.pLen ws D - 1 - k)) =
        min k (2 * Cat.pLen ws D - 1 - k) by omega] at l1
      exact l0.trans' l1
  have FL : ∀ t < Cat.pLen ws D, ∀ a, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO2 ws D))[t]? = some a →
      LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 a (Cat.zigAnc ws D t) := by
    intro t ht a ha
    obtain ⟨c, hc⟩ := getElem?_ex (l := tgtL (Cat.plusProgram ws) (Cat.cupPorts ws D) 0) (t := t) (by rw [lCU]; omega)
    have l1 := zig_jOut Cat ws (k := t) (by rw [getA_cup Cat ws (D := D) (by omega)]; exact hc) (by rw [getM_l Cat ws ht]; exact ha)
    have l2 := FCU t (by omega) c hc
    rw [show min t (2 * Cat.pLen ws D - 1 - t) = t by omega] at l2
    exact l1.symm'.trans' l2
  have FT : ∀ t < Cat.pLen ws D, ∀ a, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO5 ws D))[t]? = some a →
      LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 a (Cat.zigAnc ws D t) := by
    intro t ht a ha
    obtain ⟨a', ha'⟩ := getElem?_ex (l := tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO2 ws D)) (t := t)
      (by rw [len_idD]; exact ht)
    have l1 := zig_jIn Cat ws (k := t) (by rw [getM_l Cat ws ht]; exact ha') (by rw [getC_t Cat ws ht]; exact ha)
    exact l1.symm'.trans' (FL t ht a' ha')
  -- a letter of an identity, at its index
  have idx : ∀ (ps : List (ℕ × Bool)) (o : ℕ), LetterAt (Cat.plusProgram ws) (Cat.idPorts ws ps) o u →
      ∃ t, (tgtL (Cat.plusProgram ws) (Cat.idPorts ws ps) o)[t]? = some u := fun ps o h => by
    obtain ⟨t, ht, hx⟩ := List.getElem_of_mem ((passPiece_idPorts Cat ws ps o).letters u h)
    exact ⟨t, by rw [← hx]; exact List.getElem?_eq_getElem ht⟩
  have tlt : ∀ (ps : List (ℕ × Bool)) (o t : ℕ), (tgtL (Cat.plusProgram ws) (Cat.idPorts ws ps) o)[t]? = some u →
      t < Cat.pLen ws ps := fun ps o t h => by
    have := (List.getElem?_eq_some_iff.mp h).1; rwa [len_idD] at this
  rw [zigzag_eq] at hu
  rcases letterAt_comp.mp hu with h | h
  · unfold PlusCatalogue.zigA at h
    rcases letterAt_tensor.mp h with h | h
    · obtain ⟨k, u', hk, hl⟩ := cupPorts_cover Cat ws D 0 u h
      have hr := letterAt_range h
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      rw [lCU] at hk'
      rw [zigCls_cu Cat ws (by omega), cupCls_linked Cat ws D 0 hl, cupCls_tgt Cat ws D 0 k u' hk]
      exact ⟨by omega, (zig_liftCU Cat ws hl).trans' (FCU k hk' u' hk)⟩
    · rw [Nat.zero_add, ← hO1] at h
      obtain ⟨t, ht⟩ := idx _ _ h
      have hr := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? ht)
      rw [zigCls_s Cat ws hr.1 (by omega), idxOf_eq_of_getElem? (nd _ _) ht]
      have htl := tlt _ _ _ ht
      refine ⟨htl, ?_⟩
      rw [show Cat.zigAnc ws D t = u from Option.some.inj ((getS t htl).symm.trans ht)]
      exact Relation.EqvGen.refl _
  · rw [Nat.zero_add, lc_zigA] at h
    rcases letterAt_comp.mp h with h | h
    · unfold PlusCatalogue.zigB at h
      rcases letterAt_tensor.mp h with h | h
      · obtain ⟨t, ht⟩ := idx _ _ h
        have hr := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? ht)
        rw [zigCls_l Cat ws hr.1 (by omega), idxOf_eq_of_getElem? (nd _ _) ht]
        exact ⟨tlt _ _ _ ht, FL t (tlt _ _ _ ht) u ht⟩
      rcases letterAt_tensor.mp h with h | h
      · rw [← hO3] at h
        obtain ⟨t, ht⟩ := idx _ _ h
        have hr := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? ht)
        have htl := tlt _ _ _ ht
        rw [pLen_dualPorts] at htl
        rw [zigCls_v Cat ws hr.1 (by omega), idxOf_eq_of_getElem? (nd _ _) ht]
        exact ⟨by omega, FV t htl u ht⟩
      · rw [← hO3, ← hO4] at h
        obtain ⟨t, ht⟩ := idx _ _ h
        have hr := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? ht)
        rw [zigCls_r Cat ws hr.1 (by omega), idxOf_eq_of_getElem? (nd _ _) ht]
        exact ⟨tlt _ _ _ ht, FR t (tlt _ _ _ ht) u ht⟩
    · rw [lc_zigB] at h
      unfold PlusCatalogue.zigC at h
      rcases letterAt_tensor.mp h with h | h
      · obtain ⟨t, ht⟩ := idx _ _ h
        have hr := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? ht)
        rw [zigCls_t Cat ws hr.1 (by omega), idxOf_eq_of_getElem? (nd _ _) ht]
        exact ⟨tlt _ _ _ ht, FT t (tlt _ _ _ ht) u ht⟩
      · rw [← hO6] at h
        obtain ⟨k, u', hk, hl⟩ := capPorts_cover Cat ws D _ u h
        have hr := letterAt_range h
        have hk' := (List.getElem?_eq_some_iff.mp hk).1
        rw [lCA] at hk'
        rw [zigCls_ca Cat ws hr.1, capCls_linked Cat ws D _ hl, capCls_src Cat ws D _ k u' hk]
        exact ⟨by omega, (zig_liftCA Cat ws hl).trans' (FCA k hk' u' hk)⟩

end Strands

section Runs

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {D : List (ℕ × Bool)}

theorem zigAnc_eq {t : ℕ} (ht : t < Cat.pLen ws D) :
    Cat.zigAnc ws D t =
      shiftL (Cat.zigO1 ws D) ((tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) 0).getD t (0, 0)) := by
  unfold PlusCatalogue.zigAnc
  rw [tgtL_offset Cat ws _ (Cat.zigO1 ws D), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem (by rw [len_idD]; exact ht)]
  rfl

/-- The strand of a letter of an identity of `D` in the zigzag is its index. -/
theorem zigBack_map {o : ℕ}
    (hcls : ∀ a ∈ tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) o,
      Cat.zigCls ws D a = (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) o).idxOf a) :
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) o).map (Cat.zigBack ws D) =
      tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) 0 := by
  have nd := (passPiece_idPorts Cat ws D o).nodup
  apply List.ext_getElem (by rw [List.length_map, len_idD, len_idD])
  intro j h1 h2
  rw [List.getElem_map]
  have hj : j < (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) o).length := by simpa using h1
  have hget : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) o)[j]? =
      some ((tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) o)[j]) := List.getElem?_eq_getElem hj
  unfold PlusCatalogue.zigBack
  rw [hcls _ (List.getElem_mem hj), idxOf_eq_of_getElem? nd hget, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]

/-- **The runs of the zigzag are simulated by those of the identity of `D`**, no letter new, and the joins of the
identity lift (to the letters of the source of the zigzag). -/
theorem zigzag_runSim (hD : D ≠ []) :
    RunSim (Cat.plusProgram ws) (Cat.zigzag ws D) (Cat.idPorts ws D) (Cat.zigBack ws D) (fun _ => False)
      (fun _ => False) ∧
    LiftC (W := Cat.plusProgram ws) (Cat.zigzag ws D) (Cat.idPorts ws D) (Cat.zigBack ws D) (fun _ => False)
      (fun _ => False) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := zigO_chain Cat ws (D := D)
  have hO2 : Cat.zigO2 ws D = Cat.zigO1 ws D + leafCount (Cat.idPorts ws D) := rfl
  have hO6 : Cat.zigO6 ws D = Cat.zigO5 ws D + leafCount (Cat.idPorts ws D) := rfl
  have backL : ∀ x, Cat.zigCls ws D x < Cat.pLen ws D →
      LetterAt (Cat.plusProgram ws) (Cat.idPorts ws D) 0 (Cat.zigBack ws D x) := fun x hx => by
    have hm : Cat.zigBack ws D x ∈ tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) 0 := by
      unfold PlusCatalogue.zigBack
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [len_idD]; exact hx), Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨vb, hvb, he⟩ := List.mem_map.mp hm
    rw [← he]; exact runTgt_letter _ _ vb hvb
  have ljCls : ∀ x, LJ (Cat.plusProgram ws) (Cat.zigzag ws D) x → Cat.zigCls ws D x < Cat.pLen ws D := by
    rintro x (hx | ⟨y, hj | hj⟩)
    · exact (zig_anchor Cat ws hx).1
    · exact (zig_cls_join Cat ws hj).2
    · have := zig_cls_join Cat ws hj; rw [← this.1]; exact this.2
  have hlink : ∀ x, LetterAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 x →
      LinkedAt (Cat.plusProgram ws) (Cat.zigzag ws D) 0 x (shiftL (Cat.zigO1 ws D) (Cat.zigBack ws D x)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := zig_anchor Cat ws hx
    rw [zigAnc_eq Cat ws h1] at h2
    exact h2
  have noJB : ∀ c d, ¬ JoinsAt (Cat.plusProgram ws) (Cat.idPorts ws D) 0 c d := (passPiece_idPorts Cat ws D 0).noJoin
  have hk : keepP (fun _ : ℕ × ℕ => False) = fun _ => true := by funext vb; simp [keepP]
  have mapS : (srcLs (Cat.plusProgram ws) (Cat.zigzag ws D) 0).map (Cat.zigBack ws D) =
      tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) 0 := by
    rw [src_zigzag]
    refine zigBack_map Cat ws (fun a ha => ?_)
    have hr := tgtL_idPorts_range Cat ws _ _ ha
    exact zigCls_s Cat ws hr.1 (by omega)
  have mapT : (tgtL (Cat.plusProgram ws) (Cat.zigzag ws D) 0).map (Cat.zigBack ws D) =
      tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) 0 := by
    rw [tgt_zigzag]
    refine zigBack_map Cat ws (fun a ha => ?_)
    have hr := tgtL_idPorts_range Cat ws _ _ ha
    exact zigCls_t Cat ws hr.1 (by omega)
  refine ⟨⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun x hx _ => ⟨backL x (zig_anchor Cat ws hx).1, id⟩,
    fun x hx _ => ⟨.inl (backL x (ljCls x hx)), id⟩, fun x y hj _ => ?_,
    ⟨shiftL (Cat.zigO1 ws D), fun c d hj _ => absurd hj (noJB c d), fun x hx _ => hlink x hx⟩, ?_, ?_⟩,
    shiftL (Cat.zigO1 ws D), fun c d hj _ => absurd hj (noJB c d), fun x hx _ => hlink x hx, fun y hy _ => ⟨?_, id⟩⟩
  · unfold PlusCatalogue.zigBack
    rw [(zig_cls_join Cat ws hj).1]
    exact Relation.EqvGen.refl _
  · rw [hk, List.filter_true, List.filter_true]
    have e : (runSrc (Cat.plusProgram ws) (Cat.zigzag ws D) 0).map (fun vb => Cat.zigBack ws D vb.1) =
        (srcLs (Cat.plusProgram ws) (Cat.zigzag ws D) 0).map (Cat.zigBack ws D) := by
      simp only [srcLs, List.map_map]; rfl
    rw [e, mapS, ← srcLs_idPorts]; rfl
  · rw [hk, List.filter_true, List.filter_true]
    have e : (runTgt (Cat.plusProgram ws) (Cat.zigzag ws D) 0).map (fun vb => Cat.zigBack ws D vb.1) =
        (tgtL (Cat.plusProgram ws) (Cat.zigzag ws D) 0).map (Cat.zigBack ws D) := by
      simp only [tgtL, List.map_map]; rfl
    rw [e, mapT]; rfl
  · rcases hy with hy | ⟨z, hj | hj⟩
    · have hm := idPorts_letter Cat ws D hD y hy
      have hm' : shiftL (Cat.zigO1 ws D) y ∈ tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) (Cat.zigO1 ws D) := by
        rw [tgtL_offset]; exact List.mem_map_of_mem hm
      obtain ⟨vb, hvb, he⟩ := List.mem_map.mp hm'
      exact .inl (zig_letter_src Cat ws (he ▸ runTgt_letter _ _ vb hvb))
    · exact absurd hj (noJB y z)
    · exact absurd hj (noJB z y)

end Runs

section Occ

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {D : List (ℕ × Bool)}

theorem getElem?_exL {α : Type} {l : List α} {t : ℕ} (h : t < l.length) : ∃ a, l[t]? = some a :=
  ⟨_, List.getElem?_eq_getElem h⟩

theorem idRuns_getElem? : ∀ (ps : List (ℕ × Bool)) (o i : ℕ) (hi : i < ps.length),
    (idRuns ps o)[i]? = some (o + i, ps[i], false)
  | [], _, i, hi => by simp at hi
  | [p], o, i, hi => by
      simp only [List.length_cons, List.length_nil] at hi
      obtain rfl : i = 0 := by omega
      simp [idRuns]
  | p :: q :: ps, o, i, hi => by
      cases i with
      | zero => simp [idRuns]
      | succ i =>
          simp only [idRuns, List.getElem?_cons_succ, List.getElem_cons_succ]
          rw [idRuns_getElem? (q :: ps) (o + 1) i (by simp only [List.length_cons] at hi ⊢; omega)]
          simp only [Option.some.injEq, Prod.mk.injEq, and_true]
          omega

theorem runBlock_id_shift (Q o i : ℕ) (w kd : ℕ × Bool) :
    Cat.runBlock ws Q (o + i, w, false) kd = shiftB o (Cat.runBlock ws Q (0 + i, w, false) kd) := by
  show (⟨o + i, 0, kd.1, kd.2⟩ : OccBlock) = ⟨0 + i + o, 0, kd.1, kd.2⟩
  congr 1; omega

theorem filter_keep_false (l : List ((ℕ × ℕ) × Bool)) : l.filter (keepP (fun _ => False)) = l := by
  have hk : keepP (fun _ : ℕ × ℕ => False) = fun _ => true := by funext vb; simp [keepP]
  rw [hk, List.filter_true]

theorem idPorts_compPairs_nil : ∀ (ps : List (ℕ × Bool)) (o : ℕ), compPairs (Cat.plusProgram ws) (Cat.idPorts ws ps) o = []
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: ps, o => by
      change compPairs (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) p) o ++
        compPairs (Cat.plusProgram ws) (Cat.idPorts ws (q :: ps)) (o + 1) = []
      rw [idPorts_compPairs_nil (q :: ps)]; rfl

/-- No chain step in the identity of a string of ports. -/
theorem not_chainStep_idPorts (ps : List (ℕ × Bool)) {Q : ℕ} {B B' : OccBlock} :
    ¬ ChainStep (Cat.plusProgram ws) (Cat.idPorts ws ps) Q B B' := by
  rintro (⟨l, s, t, hm, -⟩ | ⟨T, Sr, hm, -⟩)
  · exact leaves_idPorts_noTable Cat ws ps 0 _ hm l s t rfl
  · rw [idPorts_compPairs_nil] at hm; exact List.not_mem_nil hm

/-- **Bands join the letters of chained occurrences**, letter by letter. -/
theorem chainO_letters {c : CExpr P.R.signature} {Q : ℕ} {B B' : OccBlock} (h : ChainO Cat ws c 0 Q B B') {p : ℕ}
    (hp : p < Cat.qLen ws Q) :
    LinkedAt (Cat.plusProgram ws) c 0 (blockLetter (Cat.plusProgram ws) Q B p)
      (blockLetter (Cat.plusProgram ws) Q B' p) := by
  induction h with
  | rel a b hab =>
    obtain ⟨-, -, T, Sr, hm, hst⟩ := hab
    obtain ⟨k, h1, h2⟩ := hst p hp
    obtain ⟨φ, hj⟩ := runJoins_of_compPairs (Cat.plusProgram ws) c 0 hm h1 h2
    exact Relation.EqvGen.rel _ _ ⟨φ, hj⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **The letter `p` of an occurrence at the run `i` of an identity of `D`** stands at the same position of the
target, whatever the first leaf. -/
theorem idRun_letter (o : ℕ) {Q i : ℕ} (hi : i < D.length) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q D[i]) {p : ℕ} (hp : p < Cat.qLen ws Q) :
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) o)[Cat.pLen ws (D.take i) + Cat.occPos ws Q kd p]? =
      some (blockLetter (Cat.plusProgram ws) Q (Cat.runBlock ws Q (o + i, D[i], false) kd) p) := by
  have hi' : i < (idRuns D o).length := by rw [length_idRuns]; exact hi
  have hRi : (idRuns D o)[i] = (o + i, D[i], false) :=
    Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans (idRuns_getElem? D o i hi))
  have hlen : (Cat.runsLetters ws ((idRuns D o).take i)).length = Cat.pLen ws (D.take i) := by
    rw [length_runsLetters, List.map_take, idRuns_ports]
  have hlt := runOccPos_lt Cat ws Q hk hp
  rw [tgtL_idPorts_runs, runsLetters_split Cat ws _ i hi', List.getElem?_append_right (by rw [hlen]; omega), hlen,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [length_runLetters, hRi]; exact hlt), hRi]
  exact runBlock_letter Cat ws Q _ hk hp

/-! ## The runs at the two composites -/

/-- The runs of the target of the first layer. -/
abbrev PlusCatalogue.zigRA (D : List (ℕ × Bool)) : List PRun := Cat.cupRuns ws D 0 ++ idRuns D (Cat.zigO1 ws D)

/-- The runs of the middle layer. -/
abbrev PlusCatalogue.zigRB (D : List (ℕ × Bool)) : List PRun :=
  idRuns D (Cat.zigO2 ws D) ++ (idRuns (dualPorts D) (Cat.zigO3 ws D) ++ idRuns D (Cat.zigO4 ws D))

/-- The runs of the source of the last layer. -/
abbrev PlusCatalogue.zigRC (D : List (ℕ × Bool)) : List PRun := idRuns D (Cat.zigO5 ws D) ++ Cat.capRuns ws D (Cat.zigO6 ws D)

theorem zigRA_ports : (Cat.zigRA ws D).map (·.2.1) = D ++ (dualPorts D ++ D) := by
  rw [List.map_append, cupRuns_ports, idRuns_ports, List.append_assoc]

theorem zigRB_ports : (Cat.zigRB ws D).map (·.2.1) = D ++ (dualPorts D ++ D) := by
  rw [List.map_append, List.map_append, idRuns_ports, idRuns_ports, idRuns_ports]

theorem zigRC_ports : (Cat.zigRC ws D).map (·.2.1) = D ++ (dualPorts D ++ D) := by
  rw [List.map_append, capRuns_ports, idRuns_ports]

theorem len_dualPorts (ps : List (ℕ × Bool)) : (dualPorts ps).length = ps.length := by simp [dualPorts]

theorem len_zigR : (Cat.zigRA ws D).length = 3 * D.length ∧ (Cat.zigRB ws D).length = 3 * D.length ∧
    (Cat.zigRC ws D).length = 3 * D.length := by
  simp only [PlusCatalogue.zigRA, PlusCatalogue.zigRB, PlusCatalogue.zigRC, List.length_append, length_cupRuns,
    length_idRuns, length_capRuns, len_dualPorts]
  omega

theorem zigRA_letters : Cat.runsLetters ws (Cat.zigRA ws D) = tgtL (Cat.plusProgram ws) (Cat.zigA ws D) 0 := by
  rw [runsLetters_append, ← tgtL_cupPorts_runs, ← tgtL_idPorts_runs, tgt_zigA]

theorem zigRB_letters : Cat.runsLetters ws (Cat.zigRB ws D) = Cat.zigMid ws D := by
  rw [runsLetters_append, runsLetters_append, ← tgtL_idPorts_runs, ← tgtL_idPorts_runs, ← tgtL_idPorts_runs]

theorem zigRC_letters : Cat.runsLetters ws (Cat.zigRC ws D) =
    srcLs (Cat.plusProgram ws) (Cat.zigC ws D) (Cat.zigO5 ws D) := by
  rw [runsLetters_append, ← tgtL_idPorts_runs, ← srcLs_capPorts_runs, src_zigC]

theorem zig_pairOut : (Cat.runsLetters ws (Cat.zigRA ws D), Cat.runsLetters ws (Cat.zigRB ws D)) ∈
    compPairs (Cat.plusProgram ws) (Cat.zigzag ws D) 0 := by
  rw [zigRA_letters, zigRB_letters, ← src_zigB, zigzag_eq]
  have e : compPairs (Cat.plusProgram ws) (.comp (Cat.zigA ws D) (.comp (Cat.zigB ws D) (Cat.zigC ws D))) 0 =
      (tgtL (Cat.plusProgram ws) (Cat.zigA ws D) 0,
        srcLs (Cat.plusProgram ws) (.comp (Cat.zigB ws D) (Cat.zigC ws D)) (0 + leafCount (Cat.zigA ws D))) ::
      (compPairs (Cat.plusProgram ws) (Cat.zigA ws D) 0 ++
        compPairs (Cat.plusProgram ws) (.comp (Cat.zigB ws D) (Cat.zigC ws D)) (0 + leafCount (Cat.zigA ws D))) := rfl
  rw [e, Nat.zero_add, lc_zigA]
  exact List.mem_cons.mpr (.inl rfl)

theorem zig_pairIn : (Cat.runsLetters ws (Cat.zigRB ws D), Cat.runsLetters ws (Cat.zigRC ws D)) ∈
    compPairs (Cat.plusProgram ws) (Cat.zigzag ws D) 0 := by
  rw [zigRB_letters, zigRC_letters, ← tgt_zigB, zigzag_eq]
  have e : compPairs (Cat.plusProgram ws) (.comp (Cat.zigA ws D) (.comp (Cat.zigB ws D) (Cat.zigC ws D))) 0 =
      (tgtL (Cat.plusProgram ws) (Cat.zigA ws D) 0,
        srcLs (Cat.plusProgram ws) (.comp (Cat.zigB ws D) (Cat.zigC ws D)) (0 + leafCount (Cat.zigA ws D))) ::
      (compPairs (Cat.plusProgram ws) (Cat.zigA ws D) 0 ++
        compPairs (Cat.plusProgram ws) (.comp (Cat.zigB ws D) (Cat.zigC ws D)) (0 + leafCount (Cat.zigA ws D))) := rfl
  have e2 : compPairs (Cat.plusProgram ws) (.comp (Cat.zigB ws D) (Cat.zigC ws D)) (Cat.zigO2 ws D) =
      (tgtL (Cat.plusProgram ws) (Cat.zigB ws D) (Cat.zigO2 ws D),
        srcLs (Cat.plusProgram ws) (Cat.zigC ws D) (Cat.zigO2 ws D + leafCount (Cat.zigB ws D))) ::
      (compPairs (Cat.plusProgram ws) (Cat.zigB ws D) (Cat.zigO2 ws D) ++
        compPairs (Cat.plusProgram ws) (Cat.zigC ws D) (Cat.zigO2 ws D + leafCount (Cat.zigB ws D))) := rfl
  rw [e, Nat.zero_add, lc_zigA, e2, lc_zigB]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons.mpr (.inl rfl)))

theorem runLeaf_zigRA {R : PRun} (h : R ∈ Cat.zigRA ws D) : RunLeaf Cat ws (Cat.zigzag ws D) 0 R := by
  rw [zigzag_eq]
  refine RunLeaf.comp_left ?_
  rcases List.mem_append.mp h with h | h
  · exact RunLeaf.tensor_left (runLeaf_cupRuns Cat ws D 0 h)
  · exact RunLeaf.tensor_right (by rw [Nat.zero_add]; exact runLeaf_idRuns Cat ws D _ h)

theorem runLeaf_zigRB {R : PRun} (h : R ∈ Cat.zigRB ws D) : RunLeaf Cat ws (Cat.zigzag ws D) 0 R := by
  rw [zigzag_eq]
  refine RunLeaf.comp_right ?_
  rw [Nat.zero_add, lc_zigA]
  refine RunLeaf.comp_left ?_
  rcases List.mem_append.mp h with h | h
  · exact RunLeaf.tensor_left (runLeaf_idRuns Cat ws D _ h)
  · refine RunLeaf.tensor_right ?_
    rcases List.mem_append.mp h with h | h
    · exact RunLeaf.tensor_left (runLeaf_idRuns Cat ws _ _ h)
    · exact RunLeaf.tensor_right (runLeaf_idRuns Cat ws D _ h)

theorem runLeaf_zigRC {R : PRun} (h : R ∈ Cat.zigRC ws D) : RunLeaf Cat ws (Cat.zigzag ws D) 0 R := by
  rw [zigzag_eq]
  refine RunLeaf.comp_right ?_
  rw [Nat.zero_add, lc_zigA]
  refine RunLeaf.comp_right ?_
  rw [lc_zigB]
  rcases List.mem_append.mp h with h | h
  · exact RunLeaf.tensor_left (runLeaf_idRuns Cat ws D _ h)
  · exact RunLeaf.tensor_right (runLeaf_capRuns Cat ws D _ h)

theorem chainO_zig_cu {Q : ℕ} {B B' : OccBlock} (h : ChainO Cat ws (Cat.cupPorts ws D) 0 Q B B') :
    ChainO Cat ws (Cat.zigzag ws D) 0 Q B B' := by
  rw [zigzag_eq]; exact ChainO.comp_left (ChainO.tensor_left h)

theorem chainO_zig_ca {Q : ℕ} {B B' : OccBlock} (h : ChainO Cat ws (Cat.capPorts ws D) (Cat.zigO6 ws D) Q B B') :
    ChainO Cat ws (Cat.zigzag ws D) 0 Q B B' := by
  rw [zigzag_eq]
  refine ChainO.comp_right ?_
  rw [Nat.zero_add, lc_zigA]
  refine ChainO.comp_right ?_
  rw [lc_zigB]
  exact ChainO.tensor_right h

theorem zigRA_cup {j : ℕ} (hj : j < 2 * D.length) : (Cat.zigRA ws D)[j]? = (Cat.cupRuns ws D 0)[j]? := by
  rw [List.getElem?_append_left (by rw [length_cupRuns]; exact hj)]

theorem zigRA_src (i : ℕ) : (Cat.zigRA ws D)[2 * D.length + i]? = (idRuns D (Cat.zigO1 ws D))[i]? := by
  rw [List.getElem?_append_right (by rw [length_cupRuns]; omega), length_cupRuns, Nat.add_sub_cancel_left]

theorem zigRB_l {i : ℕ} (hi : i < D.length) : (Cat.zigRB ws D)[i]? = (idRuns D (Cat.zigO2 ws D))[i]? := by
  rw [List.getElem?_append_left (by rw [length_idRuns]; exact hi)]

theorem zigRB_v {i : ℕ} (hi : i < D.length) :
    (Cat.zigRB ws D)[D.length + i]? = (idRuns (dualPorts D) (Cat.zigO3 ws D))[i]? := by
  rw [List.getElem?_append_right (by rw [length_idRuns]; omega), length_idRuns, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [length_idRuns, len_dualPorts]; exact hi)]

theorem zigRB_r (i : ℕ) : (Cat.zigRB ws D)[2 * D.length + i]? = (idRuns D (Cat.zigO4 ws D))[i]? := by
  rw [List.getElem?_append_right (by rw [length_idRuns]; omega), length_idRuns,
    List.getElem?_append_right (by rw [length_idRuns, len_dualPorts]; omega), length_idRuns, len_dualPorts]
  congr 1; omega

theorem zigRC_t {i : ℕ} (hi : i < D.length) : (Cat.zigRC ws D)[i]? = (idRuns D (Cat.zigO5 ws D))[i]? := by
  rw [List.getElem?_append_left (by rw [length_idRuns]; exact hi)]

theorem zigRC_c (j : ℕ) : (Cat.zigRC ws D)[D.length + j]? = (Cat.capRuns ws D (Cat.zigO6 ws D))[j]? := by
  rw [List.getElem?_append_right (by rw [length_idRuns]; omega), length_idRuns, Nat.add_sub_cancel_left]

/-- **The occurrences at the runs at one position of the two composites are chained by bands.** -/
theorem zig_column {Q j : ℕ} {R1 R2 R3 : PRun} (h1 : (Cat.zigRA ws D)[j]? = some R1)
    (h2 : (Cat.zigRB ws D)[j]? = some R2) (h3 : (Cat.zigRC ws D)[j]? = some R3) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q R1.2.1) :
    R2.2.1 = R1.2.1 ∧ R3.2.1 = R1.2.1 ∧
      ChainO Cat ws (Cat.zigzag ws D) 0 Q (Cat.runBlock ws Q R1 kd) (Cat.runBlock ws Q R2 kd) ∧
      ChainO Cat ws (Cat.zigzag ws D) 0 Q (Cat.runBlock ws Q R2 kd) (Cat.runBlock ws Q R3 kd) := by
  have p1 := runs_port (zigRA_ports Cat ws) h1
  have p2 := runs_port (zigRB_ports Cat ws) h2
  have p3 := runs_port (zigRC_ports Cat ws) h3
  have e2 : R2.2.1 = R1.2.1 := Option.some.inj (p2.symm.trans p1)
  have e3 : R3.2.1 = R1.2.1 := Option.some.inj (p3.symm.trans p1)
  have hp12 : (Cat.zigRA ws D).map (·.2.1) = (Cat.zigRB ws D).map (·.2.1) := by rw [zigRA_ports, zigRB_ports]
  have hp23 : (Cat.zigRB ws D).map (·.2.1) = (Cat.zigRC ws D).map (·.2.1) := by rw [zigRB_ports, zigRC_ports]
  have s12 := stepO_of_runs' Cat ws (zig_pairOut Cat ws) hp12 h1 h2 hk
  have s23 := stepO_of_runs' Cat ws (zig_pairIn Cat ws) hp23 h2 h3 (by rw [e2]; exact hk)
  have o1 := (runLeaf_zigRA Cat ws (List.mem_of_getElem? h1)).occ Cat ws (Q := Q) hk
  have o2 := (runLeaf_zigRB Cat ws (List.mem_of_getElem? h2)).occ Cat ws (Q := Q) (kd := kd) (by rw [e2]; exact hk)
  have o3 := (runLeaf_zigRC Cat ws (List.mem_of_getElem? h3)).occ Cat ws (Q := Q) (kd := kd) (by rw [e3]; exact hk)
  exact ⟨e2, e3, Relation.EqvGen.rel _ _ ⟨o1, o2, s12⟩, Relation.EqvGen.rel _ _ ⟨o2, o3, s23⟩⟩

theorem portsD_getElem? {i : ℕ} (hi : i < D.length) : (D ++ (dualPorts D ++ D))[i]? = some D[i] := by
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem portsD_getElem?_mirror {i : ℕ} (hi : i < D.length) :
    (D ++ (dualPorts D ++ D))[2 * D.length - 1 - i]? = some (dualP D[i]) := by
  rw [← List.append_assoc, List.getElem?_append_left (by simp only [List.length_append, len_dualPorts]; omega)]
  exact dualPorts_getElem? D i hi

theorem portsD_getElem?_src (i : ℕ) : (D ++ (dualPorts D ++ D))[2 * D.length + i]? = D[i]? := by
  rw [← List.append_assoc, List.getElem?_append_right (by simp only [List.length_append, len_dualPorts]; omega)]
  simp only [List.length_append, len_dualPorts]
  congr 1; omega

/-- **The occurrences of one strand are chained to the occurrence at the source**: those at the first half of the
target of the cup, at its second half (read from the other end), and at the target. -/
theorem zig_strand {Q i : ℕ} (hi : i < D.length) {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q D[i]) :
    (∀ R, (Cat.zigRA ws D)[i]? = some R → ChainO Cat ws (Cat.zigzag ws D) 0 Q (Cat.runBlock ws Q R kd)
      (Cat.runBlock ws Q (Cat.zigO1 ws D + i, D[i], false) kd)) ∧
    (∀ R, (Cat.zigRA ws D)[2 * D.length - 1 - i]? = some R →
      ChainO Cat ws (Cat.zigzag ws D) 0 Q (Cat.runBlock ws Q R (Cat.flipK ws Q D[i] kd))
        (Cat.runBlock ws Q (Cat.zigO1 ws D + i, D[i], false) kd)) ∧
    ChainO Cat ws (Cat.zigzag ws D) 0 Q (Cat.runBlock ws Q (Cat.zigO5 ws D + i, D[i], false) kd)
      (Cat.runBlock ws Q (Cat.zigO1 ws D + i, D[i], false) kd) := by
  obtain ⟨lA, lB, lC⟩ := len_zigR Cat ws (D := D)
  set n := D.length with hn
  obtain ⟨Rc, hRc⟩ := getElem?_exL (l := Cat.zigRA ws D) (t := i) (by omega)
  obtain ⟨Rc', hRc'⟩ := getElem?_exL (l := Cat.zigRA ws D) (t := 2 * n - 1 - i) (by omega)
  obtain ⟨Rl, hRl⟩ := getElem?_exL (l := Cat.zigRB ws D) (t := i) (by omega)
  obtain ⟨Rv, hRv⟩ := getElem?_exL (l := Cat.zigRB ws D) (t := 2 * n - 1 - i) (by omega)
  obtain ⟨Rr, hRr⟩ := getElem?_exL (l := Cat.zigRB ws D) (t := 2 * n + i) (by omega)
  obtain ⟨Ra1, hRa1⟩ := getElem?_exL (l := Cat.zigRC ws D) (t := 2 * n - 1 - i) (by omega)
  obtain ⟨Ra2, hRa2⟩ := getElem?_exL (l := Cat.zigRC ws D) (t := 2 * n + i) (by omega)
  have hRt : (Cat.zigRC ws D)[i]? = some (Cat.zigO5 ws D + i, D[i], false) := by
    rw [zigRC_t Cat ws hi, idRuns_getElem? D _ i hi]
  have hS : (Cat.zigRA ws D)[2 * n + i]? = some (Cat.zigO1 ws D + i, D[i], false) := by
    rw [zigRA_src, idRuns_getElem? D _ i hi]
  -- the ports
  have pc : Rc.2.1 = D[i] := Option.some.inj ((runs_port (zigRA_ports Cat ws) hRc).symm.trans (portsD_getElem? hi))
  have pc' : Rc'.2.1 = dualP D[i] :=
    Option.some.inj ((runs_port (zigRA_ports Cat ws) hRc').symm.trans (portsD_getElem?_mirror hi))
  set kd' := Cat.flipK ws Q D[i] kd with hkd'
  have hk' : kd' ∈ portOccs (Cat.plusProgram ws) Q (dualP D[i]) := flipK_mem Cat ws hk
  have hkk : Cat.flipK ws Q (dualP D[i]) kd' = kd := flipK_flipK Cat ws hk
  -- the three columns
  obtain ⟨-, -, cI1, cI2⟩ := zig_column Cat ws hRc hRl hRt (kd := kd) (by rw [pc]; exact hk)
  obtain ⟨-, ea1, cM1, cM2⟩ := zig_column Cat ws hRc' hRv hRa1 (kd := kd') (by rw [pc']; exact hk')
  obtain ⟨-, -, cS1, cS2⟩ := zig_column Cat ws hS hRr hRa2 (kd := kd) hk
  -- the band of the cup
  have hcu : ChainO Cat ws (Cat.zigzag ws D) 0 Q (Cat.runBlock ws Q Rc kd) (Cat.runBlock ws Q Rc' kd') := by
    have h1 : (Cat.cupRuns ws D 0)[i]? = some Rc := by rw [← zigRA_cup Cat ws (by omega)]; exact hRc
    have h2 : (Cat.cupRuns ws D 0)[2 * D.length - 1 - i]? = some Rc' := by
      rw [← zigRA_cup Cat ws (by omega)]; exact hRc'
    have := cupPorts_chain Cat ws Q D 0 i Rc Rc' kd h1 h2 hi (by rw [pc]; exact hk)
    rw [pc] at this
    exact chainO_zig_cu Cat ws this
  -- the band of the cap
  have hca : ChainO Cat ws (Cat.zigzag ws D) 0 Q (Cat.runBlock ws Q Ra1 kd') (Cat.runBlock ws Q Ra2 kd) := by
    have h1 : (Cat.capRuns ws D (Cat.zigO6 ws D))[n - 1 - i]? = some Ra1 := by
      rw [← zigRC_c, show n + (n - 1 - i) = 2 * n - 1 - i by omega]; exact hRa1
    have h2 : (Cat.capRuns ws D (Cat.zigO6 ws D))[2 * D.length - 1 - (n - 1 - i)]? = some Ra2 := by
      rw [← zigRC_c, show n + (2 * D.length - 1 - (n - 1 - i)) = 2 * n + i by omega]; exact hRa2
    have pa1 : Ra1.2.1 = dualP D[i] := by rw [ea1, pc']
    have := capPorts_chain Cat ws Q D _ (n - 1 - i) Ra1 Ra2 kd' h1 h2 (by omega) (by rw [pa1]; exact hk')
    rw [pa1, hkk] at this
    exact chainO_zig_ca Cat ws this
  have cA : ChainO Cat ws (Cat.zigzag ws D) 0 Q (Cat.runBlock ws Q Rc kd)
      (Cat.runBlock ws Q (Cat.zigO1 ws D + i, D[i], false) kd) :=
    Relation.EqvGen.trans _ _ _ hcu (Relation.EqvGen.trans _ _ _ cM1 (Relation.EqvGen.trans _ _ _ cM2
      (Relation.EqvGen.trans _ _ _ hca (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ cS1 cS2)))))
  refine ⟨fun R hR => ?_, fun R hR => ?_, ?_⟩
  · rw [hRc] at hR; cases hR; exact cA
  · rw [hRc'] at hR; cases hR; exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hcu) cA
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ cI1 cI2)) cA

/-- **An occurrence at a run of the first composite is chained to an occurrence at the source.** -/
theorem zig_fromRA {Q j : ℕ} {R : PRun} (hR : (Cat.zigRA ws D)[j]? = some R) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1) :
    ∃ (i : ℕ) (hi : i < D.length) (kd' : ℕ × Bool), kd' ∈ portOccs (Cat.plusProgram ws) Q D[i] ∧
      ChainO Cat ws (Cat.zigzag ws D) 0 Q (Cat.runBlock ws Q R kd)
        (Cat.runBlock ws Q (Cat.zigO1 ws D + i, D[i], false) kd') := by
  obtain ⟨lA, -, -⟩ := len_zigR Cat ws (D := D)
  have hj : j < 3 * D.length := by have := (List.getElem?_eq_some_iff.mp hR).1; omega
  have pR := runs_port (zigRA_ports Cat ws) hR
  by_cases h1 : j < D.length
  · have e : R.2.1 = D[j] := Option.some.inj (pR.symm.trans (portsD_getElem? h1))
    have hk' : kd ∈ portOccs (Cat.plusProgram ws) Q D[j] := by rw [← e]; exact hk
    exact ⟨j, h1, kd, hk', (zig_strand Cat ws h1 hk').1 R hR⟩
  by_cases h2 : j < 2 * D.length
  · obtain ⟨i, hi, rfl⟩ : ∃ i, i < D.length ∧ j = 2 * D.length - 1 - i := ⟨2 * D.length - 1 - j, by omega, by omega⟩
    have e : R.2.1 = dualP D[i] := Option.some.inj (pR.symm.trans (portsD_getElem?_mirror hi))
    have hkR : kd ∈ portOccs (Cat.plusProgram ws) Q (dualP D[i]) := by rw [← e]; exact hk
    have hk0 := flipK_mem Cat ws hkR
    have hkk := flipK_flipK Cat ws hkR
    rw [dualP_dualP] at hk0 hkk
    have := (zig_strand Cat ws hi hk0).2.1 R hR
    rw [hkk] at this
    exact ⟨i, hi, _, hk0, this⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * D.length + i := ⟨j - 2 * D.length, by omega⟩
    have hi : i < D.length := by omega
    rw [zigRA_src, idRuns_getElem? D _ i hi] at hR
    obtain rfl := Option.some.inj hR
    exact ⟨i, hi, kd, hk, Relation.EqvGen.refl _⟩

theorem zig_fromRB {Q j : ℕ} {R : PRun} (hR : (Cat.zigRB ws D)[j]? = some R) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1) :
    ∃ (i : ℕ) (hi : i < D.length) (kd' : ℕ × Bool), kd' ∈ portOccs (Cat.plusProgram ws) Q D[i] ∧
      ChainO Cat ws (Cat.zigzag ws D) 0 Q (Cat.runBlock ws Q R kd)
        (Cat.runBlock ws Q (Cat.zigO1 ws D + i, D[i], false) kd') := by
  obtain ⟨lA, lB, lC⟩ := len_zigR Cat ws (D := D)
  have hj : j < 3 * D.length := by have := (List.getElem?_eq_some_iff.mp hR).1; omega
  obtain ⟨R1, hR1⟩ := getElem?_exL (l := Cat.zigRA ws D) (t := j) (by omega)
  obtain ⟨R3, hR3⟩ := getElem?_exL (l := Cat.zigRC ws D) (t := j) (by omega)
  have e : R1.2.1 = R.2.1 :=
    Option.some.inj ((runs_port (zigRA_ports Cat ws) hR1).symm.trans (runs_port (zigRB_ports Cat ws) hR))
  have hk1 : kd ∈ portOccs (Cat.plusProgram ws) Q R1.2.1 := by rw [e]; exact hk
  obtain ⟨-, -, c1, -⟩ := zig_column Cat ws hR1 hR hR3 hk1
  obtain ⟨i, hi, kd', hk', h2⟩ := zig_fromRA Cat ws hR1 hk1
  exact ⟨i, hi, kd', hk', Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ c1) h2⟩

theorem zig_fromRC {Q j : ℕ} {R : PRun} (hR : (Cat.zigRC ws D)[j]? = some R) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1) :
    ∃ (i : ℕ) (hi : i < D.length) (kd' : ℕ × Bool), kd' ∈ portOccs (Cat.plusProgram ws) Q D[i] ∧
      ChainO Cat ws (Cat.zigzag ws D) 0 Q (Cat.runBlock ws Q R kd)
        (Cat.runBlock ws Q (Cat.zigO1 ws D + i, D[i], false) kd') := by
  obtain ⟨lA, lB, lC⟩ := len_zigR Cat ws (D := D)
  have hj : j < 3 * D.length := by have := (List.getElem?_eq_some_iff.mp hR).1; omega
  obtain ⟨R1, hR1⟩ := getElem?_exL (l := Cat.zigRA ws D) (t := j) (by omega)
  obtain ⟨R2, hR2⟩ := getElem?_exL (l := Cat.zigRB ws D) (t := j) (by omega)
  have e : R1.2.1 = R.2.1 :=
    Option.some.inj ((runs_port (zigRA_ports Cat ws) hR1).symm.trans (runs_port (zigRC_ports Cat ws) hR))
  have hk1 : kd ∈ portOccs (Cat.plusProgram ws) Q R1.2.1 := by rw [e]; exact hk
  obtain ⟨-, -, c1, c2⟩ := zig_column Cat ws hR1 hR2 hR hk1
  obtain ⟨i, hi, kd', hk', h2⟩ := zig_fromRA Cat ws hR1 hk1
  exact ⟨i, hi, kd', hk', Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ c1 c2)) h2⟩

/-- **Every occurrence of a node of nonempty string in the zigzag is chained to an occurrence at the source.** -/
theorem zig_reach {Q : ℕ} (hQ : 0 < ((Cat.plusProgram ws).word Q).length) {β : OccBlock}
    (hβ : OccAtO Cat ws (Cat.zigzag ws D) 0 Q β) :
    ∃ (i : ℕ) (hi : i < D.length) (kd : ℕ × Bool), kd ∈ portOccs (Cat.plusProgram ws) Q D[i] ∧
      ChainO Cat ws (Cat.zigzag ws D) 0 Q β (Cat.runBlock ws Q (Cat.zigO1 ws D + i, D[i], false) kd) := by
  rw [zigzag_eq] at hβ
  rcases hβ.of_comp with h | h
  · unfold PlusCatalogue.zigA at h
    rcases h.of_tensor with h | h
    · obtain ⟨j, R, kd, hR, hk, hch⟩ := cupPorts_blocks hQ D 0 β h
      have hj := (List.getElem?_eq_some_iff.mp hR).1
      rw [length_cupRuns] at hj
      obtain ⟨i, hi, kd', hk', h2⟩ := zig_fromRA Cat ws (by rw [zigRA_cup Cat ws hj]; exact hR) hk
      exact ⟨i, hi, kd', hk', Relation.EqvGen.trans _ _ _ (chainO_zig_cu Cat ws hch) h2⟩
    · rw [Nat.zero_add] at h
      change OccAtO Cat ws (Cat.idPorts ws D) (Cat.zigO1 ws D) Q β at h
      obtain ⟨i, R, hR, hk, hB⟩ := idPorts_blocks hQ D _ β h
      obtain ⟨i', hi', kd', hk', h2⟩ := zig_fromRA Cat ws (j := 2 * D.length + i) (by rw [zigRA_src]; exact hR) hk
      refine ⟨i', hi', kd', hk', ?_⟩
      rw [hB]; exact h2
  · rw [Nat.zero_add, lc_zigA] at h
    rcases h.of_comp with h | h
    · unfold PlusCatalogue.zigB at h
      rcases h.of_tensor with h | h
      · obtain ⟨i, R, hR, hk, hB⟩ := idPorts_blocks hQ D _ β h
        have hi := (List.getElem?_eq_some_iff.mp hR).1
        rw [length_idRuns] at hi
        obtain ⟨i', hi', kd', hk', h2⟩ := zig_fromRB Cat ws (j := i) (by rw [zigRB_l Cat ws hi]; exact hR) hk
        refine ⟨i', hi', kd', hk', ?_⟩
        rw [hB]; exact h2
      rcases h.of_tensor with h | h
      · change OccAtO Cat ws (Cat.idPorts ws (dualPorts D)) (Cat.zigO3 ws D) Q β at h
        obtain ⟨i, R, hR, hk, hB⟩ := idPorts_blocks hQ _ _ β h
        have hi := (List.getElem?_eq_some_iff.mp hR).1
        rw [length_idRuns, len_dualPorts] at hi
        obtain ⟨i', hi', kd', hk', h2⟩ :=
          zig_fromRB Cat ws (j := D.length + i) (by rw [zigRB_v Cat ws hi]; exact hR) hk
        refine ⟨i', hi', kd', hk', ?_⟩
        rw [hB]; exact h2
      · change OccAtO Cat ws (Cat.idPorts ws D) (Cat.zigO4 ws D) Q β at h
        obtain ⟨i, R, hR, hk, hB⟩ := idPorts_blocks hQ _ _ β h
        obtain ⟨i', hi', kd', hk', h2⟩ :=
          zig_fromRB Cat ws (j := 2 * D.length + i) (by rw [zigRB_r]; exact hR) hk
        refine ⟨i', hi', kd', hk', ?_⟩
        rw [hB]; exact h2
    · rw [lc_zigB] at h
      unfold PlusCatalogue.zigC at h
      rcases h.of_tensor with h | h
      · obtain ⟨i, R, hR, hk, hB⟩ := idPorts_blocks hQ D _ β h
        have hi := (List.getElem?_eq_some_iff.mp hR).1
        rw [length_idRuns] at hi
        obtain ⟨i', hi', kd', hk', h2⟩ := zig_fromRC Cat ws (j := i) (by rw [zigRC_t Cat ws hi]; exact hR) hk
        refine ⟨i', hi', kd', hk', ?_⟩
        rw [hB]; exact h2
      · change OccAtO Cat ws (Cat.capPorts ws D) (Cat.zigO6 ws D) Q β at h
        obtain ⟨j, R, kd, hR, hk, hch⟩ := capPorts_blocks hQ D _ β h
        obtain ⟨i, hi, kd', hk', h2⟩ := zig_fromRC Cat ws (j := D.length + j) (by rw [zigRC_c]; exact hR) hk
        exact ⟨i, hi, kd', hk', Relation.EqvGen.trans _ _ _ (chainO_zig_ca Cat ws hch) h2⟩

/-- **The occurrences of the zigzag are simulated by those of the identity of `D`**: an occurrence of the zigzag
goes to an occurrence of the identity chained, at the source, to it; an occurrence of the identity goes to its copy
at the source. -/
theorem zigzag_occSim {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (hpos : ∀ q, (GO q ∨ GB q) → 0 < ((Cat.plusProgram ws).word (addr q)).length) :
    ∃ bB bF : ℕ → OccBlock → OccBlock,
      OccSim (Cat.plusProgram ws) (Cat.zigzag ws D) (Cat.idPorts ws D) (Cat.zigBack ws D) (fun _ => False)
        (fun _ => False) addr GO GB bB bF := by
  have hO2 : Cat.zigO2 ws D = Cat.zigO1 ws D + leafCount (Cat.idPorts ws D) := rfl
  have nd := fun (ps : List (ℕ × Bool)) (o : ℕ) => (passPiece_idPorts Cat ws ps o).nodup
  have ex : ∀ {Q : ℕ}, 0 < ((Cat.plusProgram ws).word Q).length → ∀ β,
      OccAt (Cat.plusProgram ws) (Cat.zigzag ws D) Q β → ∃ β', OccAt (Cat.plusProgram ws) (Cat.idPorts ws D) Q β' ∧
        ChainLinked (Cat.plusProgram ws) (Cat.zigzag ws D) Q β (shiftB (Cat.zigO1 ws D) β') := by
    intro Q hQ β hβ
    obtain ⟨i, hi, kd, hk, hch⟩ := zig_reach Cat ws hQ hβ
    refine ⟨Cat.runBlock ws Q (0 + i, D[i], false) kd,
      (runLeaf_idRuns Cat ws D 0 (List.mem_of_getElem? (idRuns_getElem? D 0 i hi))).occ Cat ws hk, ?_⟩
    rw [← runBlock_id_shift]; exact hch.chainLinked
  -- an occurrence of the identity is the occurrence at one of its runs
  have blk : ∀ {Q : ℕ}, 0 < ((Cat.plusProgram ws).word Q).length → ∀ β,
      OccAt (Cat.plusProgram ws) (Cat.idPorts ws D) Q β → ∃ (i : ℕ) (hi : i < D.length),
        (β.off, β.rev) ∈ portOccs (Cat.plusProgram ws) Q D[i] ∧
          β = Cat.runBlock ws Q (0 + i, D[i], false) (β.off, β.rev) := by
    intro Q hQ β hβ
    obtain ⟨i, R, hR, hk, hB⟩ := idPorts_blocks hQ D 0 β hβ
    have hi := (List.getElem?_eq_some_iff.mp hR).1
    rw [length_idRuns] at hi
    rw [idRuns_getElem? D 0 i hi] at hR
    obtain rfl := Option.some.inj hR
    exact ⟨i, hi, hk, hB⟩
  refine ⟨fun q β => if h : ∃ β', OccAt (Cat.plusProgram ws) (Cat.idPorts ws D) (addr q) β' ∧
      ChainLinked (Cat.plusProgram ws) (Cat.zigzag ws D) (addr q) β (shiftB (Cat.zigO1 ws D) β') then h.choose else β,
    fun _ => shiftB (Cat.zigO1 ws D), ⟨?_, fun _ _ _ _ _ h => h, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q hq p x hx
    have hQ := hpos q (.inl hq)
    obtain ⟨hp, β, hβ, rfl⟩ := (occLetter_iff _ _ _ _ _).mp hx
    obtain ⟨i, hi, kd, hk, hch⟩ := zig_reach Cat ws hQ hβ
    have hl := zig_cls_linked Cat ws (chainO_letters Cat ws hch hp)
    have hS := idRun_letter Cat ws (Cat.zigO1 ws D) hi hk hp
    have hT := idRun_letter Cat ws 0 hi hk hp
    have hr := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hS)
    rw [zigCls_s Cat ws hr.1 (by omega), idxOf_eq_of_getElem? (nd _ _) hS] at hl
    refine ⟨fun h => h, blockLetter (Cat.plusProgram ws) (addr q) (Cat.runBlock ws (addr q) (0 + i, D[i], false) kd) p,
      (occLetter_iff _ _ _ _ _).mpr ⟨hp, _,
        (runLeaf_idRuns Cat ws D 0 (List.mem_of_getElem? (idRuns_getElem? D 0 i hi))).occ Cat ws hk, rfl⟩, ?_⟩
    unfold PlusCatalogue.zigBack
    rw [hl, List.getD_eq_getElem?_getD, hT, Option.getD_some]
    exact Relation.EqvGen.refl _
  · intro q hq β hβ
    have e := ex (hpos q (.inr hq)) β hβ
    rw [dite_eq_left e]
    exact e.choose_spec.1
  · intro q _ β β' _ _ hst
    exact absurd hst (not_chainStep_idPorts Cat ws D)
  · intro q hq β hβ
    have e := ex (hpos q (.inr hq)) β hβ
    rw [dite_eq_left e]
    exact e.choose_spec.2
  · intro q hq hQ β ks hβ hks
    obtain ⟨i, hi, hk, hB⟩ := blk hQ β hβ
    have hRt : (Cat.zigRC ws D)[i]? = some (Cat.zigO5 ws D + i, D[i], false) := by
      rw [zigRC_t Cat ws hi, idRuns_getElem? D _ i hi]
    refine ⟨Cat.runBlock ws (addr q) (Cat.zigO5 ws D + i, D[i], false) (β.off, β.rev),
      (runLeaf_zigRC Cat ws (List.mem_of_getElem? hRt)).occ Cat ws hk, fun p hp => ?_, ?_⟩
    · have h1 := hks p hp
      unfold tgtN at h1 ⊢
      rw [filter_keep_false] at h1 ⊢
      change (tgtL (Cat.plusProgram ws) (Cat.idPorts ws D) 0)[ks p]? = _ at h1
      change (tgtL (Cat.plusProgram ws) (Cat.zigzag ws D) 0)[ks p]? = _
      rw [tgt_zigzag, tgtL_offset Cat ws _ (Cat.zigO5 ws D), List.getElem?_map, h1, runBlock_id_shift, ← hB]
      rfl
    · show ChainLinked _ _ _ (shiftB (Cat.zigO1 ws D) β) _
      rw [hB, ← runBlock_id_shift]
      exact ChainO.chainLinked (Relation.EqvGen.symm _ _ (zig_strand Cat ws hi hk).2.2)
  · intro q hq hQ β ks hβ hks
    obtain ⟨i, hi, hk, hB⟩ := blk hQ β hβ
    have hS : (Cat.zigRA ws D)[2 * D.length + i]? = some (Cat.zigO1 ws D + i, D[i], false) := by
      rw [zigRA_src, idRuns_getElem? D _ i hi]
    refine ⟨shiftB (Cat.zigO1 ws D) β, ?_, fun p hp => ?_, Relation.EqvGen.refl _⟩
    · rw [hB, ← runBlock_id_shift]
      exact (runLeaf_zigRA Cat ws (List.mem_of_getElem? hS)).occ Cat ws hk
    · have h1 := hks p hp
      unfold srcN at h1 ⊢
      rw [filter_keep_false] at h1 ⊢
      change (srcLs (Cat.plusProgram ws) (Cat.idPorts ws D) 0)[ks p]? = _ at h1
      change (srcLs (Cat.plusProgram ws) (Cat.zigzag ws D) 0)[ks p]? = _
      rw [srcLs_idPorts] at h1
      rw [src_zigzag, tgtL_offset Cat ws _ (Cat.zigO1 ws D), List.getElem?_map, h1]
      rfl

end Occ

section Main

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The zigzag of a nonempty string of ports is simulated by its identity**, for the runs and the occurrences, no
letter new: a letter goes back to the letter of its strand, the joins of the identity lift to the source of the
zigzag, an occurrence of the zigzag goes to an occurrence of the identity chained to it at the source, and an
occurrence of the identity goes to its copy at the source. -/
theorem zigzag_sim {D : List (ℕ × Bool)} (hD : D ≠ []) {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (haddr : ∀ x, (GO x ∨ GB x) → addr x < Cat.n0 ws)
    (hpos : ∀ q, (GO q ∨ GB q) → 0 < ((Cat.plusProgram ws).word (addr q)).length) :
    ∃ (back : ℕ × ℕ → ℕ × ℕ) (bB bF : ℕ → OccBlock → OccBlock),
      RunSim (Cat.plusProgram ws) (Cat.zigzag ws D) (Cat.idPorts ws D) back (fun _ => False) (fun _ => False) ∧
      LiftC (W := Cat.plusProgram ws) (Cat.zigzag ws D) (Cat.idPorts ws D) back (fun _ => False) (fun _ => False) ∧
      OccSim (Cat.plusProgram ws) (Cat.zigzag ws D) (Cat.idPorts ws D) back (fun _ => False) (fun _ => False) addr GO GB
        bB bF := by
  have _ := haddr
  obtain ⟨hR, hL⟩ := zigzag_runSim Cat ws hD
  obtain ⟨bB, bF, hO⟩ := zigzag_occSim Cat ws (D := D) hpos
  exact ⟨_, bB, bF, hR, hL, hO⟩

end Main

end SymPlGH.Paper.Section14Record
