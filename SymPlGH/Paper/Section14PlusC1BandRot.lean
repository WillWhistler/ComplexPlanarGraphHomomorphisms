module

public import SymPlGH.Paper.Section14PlusC1BandRows
public import SymPlGH.Paper.Section14PlusC1CupT
public import SymPlGH.Paper.Section14PlusDiscRotateEntries

/-!
# The letters of the cups of the wraps of a rotation (Lemma 14.36)

A rotation `.rotate a k` whose first items `c₁` are nodes wraps the disc of `a` by the duals of its items, the wrap
number `t` from the outside by the item number `t` from the end, whose port is the port number `t` of the dual ports;
the cup of its letters stands at the leaf `o + 2 t` of the nested cups of the dual ports. The entries of one letter of
the rotation (`rotateEntries`) read the letter `u` of that cup as the letter `u` of the cup of the wrap:
`rotate_bandCov`.

* `cupGroupInv_port`, `lensSplit_port`: the letter number `Σ_{s < t} ls_s + u` is the letter `u` of the port `t`;
* `rotateLens_nodes`: for items that are nodes the letter counts of the wraps are those of the dual ports;
* `band_getElem_flatten_prefix`: the letter `u` of the block `j` of a spelled string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- **The letter number `Σ_{s < t} ls_s + u` of nested cups is the letter `u` of the cup number `t`**, two leaves per
cup from the outside. -/
theorem cupGroupInv_port : ∀ (ls : List ℕ) (o t u : ℕ), t < ls.length → u < ls.getD t 0 →
    cupGroupInv ls o ((ls.take t).sum + u) = (o + 2 * t, u)
  | [], _, _, _, h, _ => by simp at h
  | [n], o, t, u, ht, hu => by
      have : t = 0 := by simp at ht; omega
      subst this
      simp [cupGroupInv]
  | n :: m :: ns, o, t, u, ht, hu => by
      rcases t with _ | t
      · simp only [List.getD_cons_zero] at hu
        simp [cupGroupInv, hu]
      · simp only [List.getD_cons_succ] at hu
        have ht' : t < (m :: ns).length := by simp at ht ⊢; omega
        have ih := cupGroupInv_port (m :: ns) (o + 2) t u ht' hu
        simp only [List.take_succ_cons, List.sum_cons]
        rw [cupGroupInv, if_neg (by omega), show n + ((m :: ns).take t).sum + u - n = ((m :: ns).take t).sum + u by omega,
          ih]
        congr 1; omega

/-- **The letter number `Σ_{s < t} ls_s + u` is the letter `u` of the part number `t`.** -/
theorem lensSplit_port : ∀ (ls : List ℕ) (t u : ℕ), t < ls.length → u < ls.getD t 0 →
    lensSplit ls ((ls.take t).sum + u) = (t, u)
  | [], _, _, h, _ => by simp at h
  | n :: ns, t, u, ht, hu => by
      rcases t with _ | t
      · simp only [List.getD_cons_zero] at hu
        simp [lensSplit, hu]
      · simp only [List.getD_cons_succ] at hu
        have ih := lensSplit_port ns t u (by simp at ht; omega) hu
        simp only [List.take_succ_cons, List.sum_cons, lensSplit]
        rw [show n + (ns.take t).sum + u - n = (ns.take t).sum + u by omega, ih]
        simp [show ¬ (n + (List.take t ns).sum + u < n) by omega]

theorem take_sum_add_lt_sum : ∀ (ls : List ℕ) (t u : ℕ), t < ls.length → u < ls.getD t 0 →
    (ls.take t).sum + u < ls.sum
  | [], _, _, h, _ => by simp at h
  | n :: ns, t, u, ht, hu => by
      rcases t with _ | t
      · simp only [List.getD_cons_zero] at hu; simp; omega
      · simp only [List.getD_cons_succ] at hu
        have := take_sum_add_lt_sum ns t u (by simp at ht; omega) hu
        simp; omega

/-- **The letter `u` of the block number `j` of a string spelled by its blocks.** -/
theorem band_getElem_flatten_prefix {α : Type} : ∀ (Xs : List (List α)) (j u : ℕ), u < (Xs.getD j []).length →
    Xs.flatten[((Xs.take j).map List.length).sum + u]? = (Xs.getD j [])[u]?
  | [], j, u, h => by simp at h
  | X :: Xs, 0, u, h => by
      simp only [List.getD_cons_zero] at h
      simp [List.getElem?_append_left h]
  | X :: Xs, j + 1, u, h => by
      simp only [List.getD_cons_succ] at h
      simp only [List.flatten_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ]
      rw [List.getElem?_append_right (by omega), show X.length + (List.map List.length (List.take j Xs)).sum + u -
        X.length = (List.map List.length (List.take j Xs)).sum + u by omega]
      exact band_getElem_flatten_prefix Xs j u h

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **For items that are nodes the letter counts of the wraps of a rotation are those of the dual ports.** -/
theorem rotateLens_nodes : ∀ (c₁ : List Item), c₁.all (itemIsNode ws) = true →
    rotateLens Cat ws c₁ = cupGroupLens (Cat.plusProgram ws) (dualPorts (Cat.ports ws c₁))
  | [], _ => by simp [rotateLens, cupGroupLens, dualPorts, PlusCatalogue.ports]
  | it :: rest, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have ih := rotateLens_nodes rest h2
      cases it with
      | wire a => simp [itemIsNode] at h1
      | node p b =>
          simp only [rotateLens, List.map_cons, List.reverse_cons] at ih ⊢
          rw [ih]
          simp only [cupGroupLens, dualPorts, PlusCatalogue.ports, List.flatMap_cons, PlusCatalogue.itemPorts,
            List.reverse_append, List.map_append, discLetters, PlusCatalogue.pws]
          simp [Record.Direct.portWordAt_flip, WordNode.dualWord]

theorem band_rotateLens_getD (c₁ : List Item) (t : ℕ) (ht : t < c₁.length) :
    (rotateLens Cat ws c₁).getD t 0 = (discLetters Cat ws [c₁.reverse.getD t (.node 0 false)]).length := by
  have h : t < c₁.reverse.length := by simpa using ht
  simp only [rotateLens, List.getD_eq_getElem?_getD, ← List.map_reverse, List.getElem?_map,
    List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]

/-- **The entries of one letter of a rotation read the cups of its wraps**: the letter `u` of the cup of the dual port
number `t` at the leaf `oCq + 2 t` is read as the letter `u` of the cup of the wrap number `t`, at the path of that
cup, for first items that are nodes. -/
theorem rotate_bandCov (c₁ c₂ : List Item) (hall : c₁.all (itemIsNode ws) = true) (oCq oQ oP oD oR' : ℕ) {t u : ℕ}
    (ht : t < c₁.length) (hu : u < (discLetters Cat ws [c₁.reverse.getD t (.node 0 false)]).length) :
    ∃ e ∈ rotateEntries Cat ws c₁ c₂ oCq oQ oP oD oR',
      e.1 ++ e.2.2.1 = rotatePath t ++ [Step.compL, Step.tens_r] ∧ BandCov e (oCq + 2 * t, 0 + u) u := by
  set W := Cat.plusProgram ws
  set Qp := dualPorts (Cat.ports ws c₁)
  have hls := rotateLens_nodes Cat ws c₁ hall
  have hlen : (rotateLens Cat ws c₁).length = c₁.length := by simp [rotateLens]
  have hu' : u < (rotateLens Cat ws c₁).getD t 0 := by rw [band_rotateLens_getD Cat ws c₁ t ht]; exact hu
  have ht' : t < (rotateLens Cat ws c₁).length := by rw [hlen]; exact ht
  set g := ((rotateLens Cat ws c₁).take t).sum + u with hg
  have hgn : g < (rotateLens Cat ws c₁).sum := take_sum_add_lt_sum _ t u ht' hu'
  have hinv : cupGroupInv (cupGroupLens W Qp) oCq g = (oCq + 2 * t, u) := by
    rw [hg, ← hls]; exact cupGroupInv_port _ oCq t u ht' hu'
  have hflat : g < (Qp.flatMap (portWordAt W)).length := by
    have e : (Qp.flatMap (portWordAt W)).length = (cupGroupLens W Qp).sum := by
      simp [cupGroupLens, List.length_flatMap]
    rw [e, ← hls]; exact hgn
  obtain ⟨⟨hb1, hb2⟩, hidx, -⟩ := cupGroupInv_spec Cat ws W Qp oCq g hflat
  rw [hinv] at hb1 hb2 hidx
  have hsplit : lensSplit (rotateLens Cat ws c₁) g = (t, u) := lensSplit_port _ t u ht' hu'
  have hmem := idxEntries_mem (o := oCq) (nLeaves := leafCount (Cat.cupPorts ws Qp))
    (bound := (cupGroupLens W Qp).sum + 1)
    (idx := fun x => (cupGroupIndex (cupGroupLens W Qp) oCq x).filter (· < (rotateLens Cat ws c₁).sum))
    (tgt := rotateCupKey (rotateLens Cat ws c₁)) (x := (oCq + 2 * t, u)) (j := g)
    (by simp only [hidx, Option.filter_some, decide_eq_true hgn, ite_true]) hb1 hb2
    (by
      have : u < (cupGroupLens W Qp).sum := by
        rw [← hls]; exact lt_of_le_of_lt (Nat.le_add_left u _) hgn
      simp only; omega)
  refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hmem))),
    ?_, Or.inr ?_⟩
  · simp [partL, rotateCupKey, hsplit]
  · simp [partL, rotateCupKey, hsplit]

end SymPlGH.Paper.Section14Composite
