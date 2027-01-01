module

public import SymPlGH.Paper.Section14PlusDiscRotHalves
public import SymPlGH.Paper.Section14PlusDiscGeomSeamNodes
public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyBandCap

/-!
# The letter entries of the ports of the map of a rotated form (Section 14.10, Lemma 14.47)

The letters of the parts of the expansion read through an index of their letters (`idxEntries`): every letter of a
range of leaves with an index `j` gets the entry of one letter taking it to the letter of the disc at the path and the
offsets `tgt j`; read by `extMapOne`, such an entry gives the letter of the disc at its own letter
(`letterAtEntry_one`).

For the map of a rotated form (`rotPortEntries`): the letters of the cups of the dual ports go to the cup letters of
their wraps, the letters of the identities of the ports to the same cup letters in the reverse order, the letters of
the identities of the dual ports to the left identities of their wraps (one window of the letters per wrap), the letters
of the caps of the ports to the final cap of the pairing, and the letters of the identities of the rest of the target to
the target of the whole disc.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

/-! ## Entries read through an index of the letters -/

/-- **The entries of the letters of the leaves `o, …, o + nLeaves - 1` with an index**, one per letter of place below
`bound`: the letter `(o', p)` of index `j` goes to the path `(tgt j).1` with the offsets `(tgt j).2`. -/
def idxEntries (o nLeaves bound : ℕ) (idx : ℕ × ℕ → Option ℕ) (tgt : ℕ → List Step × ℕ × ℕ) : List LetterEntry :=
  (List.range nLeaves).flatMap fun a => (List.range bound).filterMap fun p =>
    (idx (o + a, p)).map fun j => partL (tgt j).1 (o + a) (.ext rotOneTag [p, (tgt j).2.1, (tgt j).2.2])

theorem idxEntries_mem {o nLeaves bound : ℕ} {idx : ℕ × ℕ → Option ℕ} {tgt : ℕ → List Step × ℕ × ℕ} {x : ℕ × ℕ}
    {j : ℕ} (hj : idx x = some j) (hlo : o ≤ x.1) (hhi : x.1 < o + nLeaves) (hb : x.2 < bound) :
    partL (tgt j).1 x.1 (.ext rotOneTag [x.2, (tgt j).2.1, (tgt j).2.2]) ∈ idxEntries o nLeaves bound idx tgt := by
  unfold idxEntries
  refine List.mem_flatMap.mpr ⟨x.1 - o, List.mem_range.mpr (by omega), List.mem_filterMap.mpr ⟨x.2,
    List.mem_range.mpr hb, ?_⟩⟩
  rw [show o + (x.1 - o) = x.1 by omega, hj]
  rfl

/-- The entries read through an index are entries of one letter. -/
theorem idxEntries_one {o nLeaves bound : ℕ} {idx : ℕ × ℕ → Option ℕ} {tgt : ℕ → List Step × ℕ × ℕ}
    {e : LetterEntry} (he : e ∈ idxEntries o nLeaves bound idx tgt) :
    ∃ x j, idx x = some j ∧ e = partL (tgt j).1 x.1 (.ext rotOneTag [x.2, (tgt j).2.1, (tgt j).2.2]) := by
  unfold idxEntries at he
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp he
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp ha
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hp
  exact ⟨(o + a, p), j, hj, rfl⟩

variable {P : PlusData}

/-- **The letter of the disc at an entry of one letter**, read by `extMapOne`: the letter `(oT, p)` of the entry goes
to the letter `(base + dl, dp)` at the leaf `base` of the path of the entry; no other letter is covered. -/
theorem letterAtEntry_one (ws : WordProgram) (c : CExpr P.R.signature) (pre q : List Step) (w : Word) (oT p dl dp : ℕ)
    (x : ℕ × ℕ) :
    letterAtEntry ws c extMapOne (pre, w, (q, oT, .ext rotOneTag [p, dl, dp])) x =
      if x = (oT, p) then some (compressedBase c (pre ++ q) 0 + dl, dp) else none := by
  simp only [letterAtEntry, extMapOne, rotOneTag, true_and, List.getD_cons_zero, List.getD_cons_succ]

/-! ## The entries of the ports of the map of a rotated form -/

/-- **The place of a letter number in a string of words**: the word and the place in it, for the word lengths `ls`. -/
def lensSplit : List ℕ → ℕ → ℕ × ℕ
  | [], j => (0, j)
  | n :: ns, j => if j < n then (0, j) else ((lensSplit ns (j - n)).1 + 1, (lensSplit ns (j - n)).2)

variable (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The path to the wrap number `t`** of the disc of the map of a rotated form with the seams `ss`. -/
def rotWrapPath {α β : Type} (oR : Option α) (oL : Option β) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (t : ℕ) : List Step :=
  [Step.compL] ++ inclPre oR ++ inclPre oL ++ seamWrapSteps ss t

/-- **The cup letter of the letter number `j` of the dual ports**: the letter `u` of the cup of its wrap `t`, the cup
of the letters `u` standing at the leaf `2 u` of the nested cups. -/
def rotCupKey {α β : Type} (oR : Option α) (oL : Option β) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (ls : List ℕ) (j : ℕ) : List Step × ℕ × ℕ :=
  (rotWrapPath oR oL ss (lensSplit ls j).1 ++ [Step.compL, Step.tens_r], 2 * (lensSplit ls j).2, 0)

/-- **The cap letter of the slot `i` of the final pairing**, the caps of the letters of the ports standing at their
slots of the nested caps. -/
def rotCapKey (flatPs : List (ℕ × Bool)) (i : ℕ) : List Step × ℕ × ℕ :=
  ([Step.compR, Step.tens_r, Step.tens_l], capSlotBase Cat ws flatPs i, 0)

/-- **The entries of the ports of the map of a rotated form**, its expansion having the cups of the dual ports `Qp` at
the leaf `oCq`, the identities of the ports `Pp` at `oP₁` and `oP`, the identities of the dual ports at `oQ`, the caps
of the ports at `oD` and the identities of the rest `Rest` of the target and of the ports at `oR'`: the cups and the
identities of the ports go to the cup letters of the wraps (the identities of the ports in the reverse order), the
identities of the dual ports to the left identities of the wraps (the window of the letters of each wrap), the caps to
the final cap, the last identities to the target of the whole disc. -/
def rotPortEntries {α β : Type} (oR : Option α) (oL : Option β) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (Qp Pp Rest : List (ℕ × Bool)) (oCq oP₁ oQ oP oD oR' : ℕ) : List LetterEntry :=
  let W := Cat.plusProgram ws
  let ls := cupGroupLens W Qp
  let n := ls.sum
  let b := n + 1
  let rev := fun j => n - 1 - j
  idxEntries oCq (leafCount (Cat.cupPorts ws Qp)) b (cupGroupIndex ls oCq) (rotCupKey oR oL ss ls) ++
    idxEntries oP₁ (leafCount (Cat.idPorts ws Pp)) b (fun x => identsLetter (portLens W Pp) (x.1 - oP₁) x.2)
      (fun i => rotCupKey oR oL ss ls (rev i)) ++
    (List.range Qp.length).map (fun t => partL (rotWrapPath oR oL ss t ++ [Step.compR, Step.compR, Step.tens_l]) oQ
      (.idents ls (ls.take t).sum (some ((ls.take t).sum + ls.getD t 0)))) ++
    idxEntries oP (leafCount (Cat.idPorts ws Pp)) b (fun x => identsLetter (portLens W Pp) (x.1 - oP) x.2)
      (fun i => rotCupKey oR oL ss ls (rev i)) ++
    idxEntries oD (leafCount (Cat.capPorts ws Pp)) b (capGroupIndex (portLens W Pp) oD)
      (rotCapKey Cat ws (leafPorts Cat ws (Cat.pws ws Pp))) ++
    [partL [] oR' (.front (portLens W (Rest ++ Pp)) 0 0 none)]

end SymPlGH.Paper.Section14Composite
