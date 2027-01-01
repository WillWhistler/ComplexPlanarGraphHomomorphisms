module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivTop
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseDiagram

/-!
# The chain of cups on the map of the form of the content of the face of `ra` (Lemma 14.8)

The `k`-th node of a chain of cups on a node with a source expands to the expansion of the node with the first
`k + 1` placed cups (`plusFrom_cupChain_src`); so the top of the cups on the map of the form of the content of the
face of `ra` expands to the old expansion of the map, renamed, with the cups of the pieces placed one after the other
at the same cut as the content (`m2Subdiv_tagged_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P}

/-- **The expansion of a chain of cups on a node with a source**: the `k`-th node of a chain of cups on `a` expands to the expansion of `a`
with the first `k + 1` placed cups. -/
theorem plusFrom_cupChain_src (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    (legs : ℕ → Option (List Item × List Item)) (es : List ENode) (ps : List ℕ) (a i n : ℕ)
    (hchain : ∀ k (hk : k < ps.length), ∃ h : n + k < es.length,
      es[n + k] = .placeCup (ps[k]) (if k = 0 then a else n + k - 1) (i + nodesLetters ws (ps.take k)))
    (ha : a < n) {x : CExpr P.R.signature} (hx : (Cat.plusFrom ws leg K legs 0 [] es).getD a none = some x)
    {src tgt : List Item} (hl : legs a = some (src, tgt)) {s : List Item × List Item}
    (hs : splitItems ws i tgt = some s)
    (hlk : ∀ k (hk : k < ps.length), legs (n + k) =
      some (src, s.1 ++ fwdItems (ps.take (k + 1)) ++ dualRevItems (ps.take (k + 1)) ++ s.2))
    (hne : ∀ it ∈ s.1 ++ fwdItems ps, it.word ws ≠ []) :
    ∀ k (hk : k < ps.length),
      (Cat.plusFrom ws leg K legs 0 [] es).getD (n + k) none = some (Cat.chainE ws x (Cat.cupDatas ws s ps (k + 1))) := by
  obtain ⟨hcut, hlen⟩ := splitItems_spec ws i tgt s hs
  intro k hk
  induction k with
  | zero =>
    obtain ⟨hlt, he⟩ := hchain 0 hk
    simp only [↓reduceIte, List.take_zero, nodesLetters, List.map_nil, List.sum_nil, Nat.add_zero] at he
    rw [PlusCatalogue.plusFrom_placeCup (Cat := Cat) (ws := ws) leg K legs es hlt he (by omega), hx, hl]
    simp only [Option.bind_some, hs, Option.map_some]
    simp [PlusCatalogue.chainE, PlusCatalogue.cupDatas, PlusCatalogue.cupData, fwdItems, dualRevItems,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  | succ k ih =>
    obtain ⟨hlt, he⟩ := hchain (k + 1) hk
    simp only [Nat.add_one_ne_zero, ↓reduceIte, show n + (k + 1) - 1 = n + k by omega] at he
    have hk' : k < ps.length := by omega
    have hsplit : splitItems ws (i + nodesLetters ws (ps.take (k + 1)))
        (s.1 ++ fwdItems (ps.take (k + 1)) ++ dualRevItems (ps.take (k + 1)) ++ s.2) =
        some (s.1 ++ fwdItems (ps.take (k + 1)), dualRevItems (ps.take (k + 1)) ++ s.2) := by
      have e1 : (itemsWord ws (s.1 ++ fwdItems (ps.take (k + 1)))).length =
          i + nodesLetters ws (ps.take (k + 1)) := by
        rw [itemsWord_append_cc, List.length_append, hlen, itemsWord_fwdItems_length]
      rw [← e1, List.append_assoc (s.1 ++ fwdItems (ps.take (k + 1)))]
      refine splitItems_of_append ws _ _ fun it hit => hne it ?_
      rcases List.mem_append.mp hit with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (by
          simp only [fwdItems, List.mem_map] at h ⊢
          obtain ⟨p, hp, rfl⟩ := h
          exact ⟨p, List.mem_of_mem_take hp, rfl⟩)
    rw [PlusCatalogue.plusFrom_placeCup (Cat := Cat) (ws := ws) leg K legs es hlt he (by omega), ih hk', hlk k hk']
    simp only [Option.bind_some, hsplit, Option.map_some]
    rw [PlusCatalogue.cupDatas_succ Cat ws s ps (k + 1), PlusCatalogue.chainE_snoc]
    simp only [PlusCatalogue.cupData, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]


variable {K : RecordKit} {v rs r₁ : Record} {d : ℕ} (hs : m2Subdiv v d = some rs)
include hs

/-- **The top of the cups on the map of the form of the content of the face of `ra`** expands to the old expansion
of the map, renamed, with the cups of the pieces placed at the cut of the content. -/
theorem m2Subdiv_tagged_map (hcore : m2Core v d = some r₁) (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hI : RunInvCore K v) (hcov : Record.Covered Cat K v) (hface : ∃ f ∈ v.faces, v.m2Ra d ∈ f.1)
    (hform : ∃ fm ∈ v.forms, fm.node = (v.m2CupFace d).2.2)
    (hcut : ∀ tgt, v.exprLegs K (v.m2CupFace d).2.2 = some ([], tgt) →
      ∃ s, splitItems v.program (v.m2Pos d) tgt = some s)
    (hne : ∀ p < r₁.program.length, r₁.program.word p ≠ []) (hpn : v.m2Pn d ≠ [])
    (hsome : ∃ X, (Cat.plusFrom v.program (Cat.legTag v.program) K (v.exprLegs K) 0 [] v.exprs).getD
      (v.m2Form d).map none = some X) :
    ∃ srcm tgt s, v.exprLegs K (v.m2CupFace d).2.2 = some ([], tgt) ∧
      v.exprLegs K (v.m2Form d).map = some (srcm, tgt) ∧ splitItems v.program (v.m2Pos d) tgt = some s ∧
      Record.nodeTagged Cat K rs (v.exprs.length + (v.m2Pn d).length + ((v.m2Pn d).length - 1)) =
        Cat.chainE rs.program (renameP (extRen Cat v rs) (Record.nodeTagged Cat K v (v.m2Form d).map))
          (Cat.cupDatas rs.program s (v.m2Pn d) (v.m2Pn d).length) := by
  obtain ⟨srcm, tgt, s, hlc, hlm, hsp, hch⟩ := m2_chains_typed hI hcore hface hform hcut hK hne
  have hX := m2Core_extends hcore
  have hon := itemsOn_of_wellTyped hI.typed
  obtain ⟨hmap, -, -⟩ := m2_map_facts hI hface hform
  obtain ⟨X, hXs⟩ := hsome
  obtain ⟨more, hm⟩ := hX.program
  have hTon : ∀ it ∈ tgt, it.InProgram v.program := fun it hit => hon _ _ hlc it (by simpa using hit)
  have hsp' : splitItems r₁.program (v.m2Pos d) tgt = some s := by
    rw [hm, splitItems_append' _ _ _ _ hTon]; exact hsp
  refine ⟨srcm, tgt, s, hlc, hlm, hsp, ?_⟩
  have hpos : 0 < (v.m2Pn d).length := List.length_pos_iff.mpr hpn
  have hxa : (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD
      (v.m2Form d).map none = some (renameP (extRen Cat v r₁) X) := by
    rw [plusFrom_extendOf hCat hK hI.backward hI.typed hI.exprsBelow hI.exprBackward hcov hX hmap, hXs]; rfl
  have hXv : Record.nodeTagged Cat K v (v.m2Form d).map = X := by
    unfold Record.nodeTagged; rw [hXs]; rfl
  have hlk : ∀ k (hk : k < (v.m2Pn d).length), r₁.exprLegs K (v.exprs.length + (v.m2Pn d).length + k) =
      some (srcm, s.1 ++ fwdItems ((v.m2Pn d).take (k + 1)) ++ dualRevItems ((v.m2Pn d).take (k + 1)) ++ s.2) :=
    fun k hk => (hch k hk).2.1
  have hnei : ∀ it ∈ s.1 ++ fwdItems (v.m2Pn d), it.word r₁.program ≠ [] := by
    intro it hit
    have hk1 : (v.m2Pn d).length - 1 + 1 = (v.m2Pn d).length := Nat.sub_add_cancel hpos
    have hin := (hch ((v.m2Pn d).length - 1) (by omega)).1.2.2.2 it (by
      simp only [List.nil_append, m2ChainTgt, hk1, List.take_length]
      rcases List.mem_append.mp hit with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
    cases it with
    | node j b =>
      have := hne j hin
      cases b <;> simp [Item.word, WordNode.dualWord, this]
    | wire x => simp [Item.word]
  have key := plusFrom_cupChain_src (Cat := Cat) r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) r₁.exprs
    (v.m2Pn d) (v.m2Form d).map (v.m2Pos d) (v.exprs.length + (v.m2Pn d).length)
    (fun k hk => m2Core_getElem_second hcore k hk) (by omega) hxa
    ((exprLegs_extend hK hX hI.backward hI.exprsBelow hon _ hmap).trans hlm)
    hsp' hlk hnei ((v.m2Pn d).length - 1) (by omega)
  have hprog := m2Subdiv_program_core hs hcore
  have hex := m2Subdiv_exprs_core hs hcore
  rw [nodeTagged_congr hprog hex, hXv, hprog]
  have er : extRen Cat v rs = extRen Cat v r₁ := by unfold extRen; rw [hprog]
  rw [er]
  unfold Record.nodeTagged
  rw [key, Nat.sub_add_cancel hpos]
  rfl

end SymPlGH.Paper.Section14Record
