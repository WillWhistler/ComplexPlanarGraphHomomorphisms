module

public import SymPlGH.Paper.Section14RibbonEndsDegree
public import SymPlGH.Paper.Section14RecordWiringRuns
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts
public import SymPlGH.Paper.Section14RecordPlusRunsChainRibbonJoins
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs
public import SymPlGH.Paper.Section14RecordPlusRunsChainFlatDSlots
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat

/-!
# Lemma 14.40 (RB2): where the wires of a node leave its ribbon (Section 14.10.1)

(RB2) of Lemma 14.40 at the closed diagram `D⁺`: wherever the wires of an occurrence of a node `Y` leave a bend or a
crossing, they continue as a band to an occurrence of `Y`, or they end at legs of local tensors, `Y` being then a
leaf of the program; or `Y` is a concatenation or a dual, and the same holds for the wires of each of its children.

The ribbon of `Y` is one path of occurrences through every occurrence of `Y`, consecutive ones the two sides of a
crossing, the two legs of a bend or the two ends of a band (`Record.ChainSpec`). Along it the wires of `Y` continue
from occurrence to occurrence; at its two ends they leave it.

* `Record.ribbonEnds_legs`: for every node `Y` with a ribbon and every letter `p` of its string, the wire of `p`
  leaves the ribbon at each of its two ends by a join to a letter that is no occurrence of `p`, two different joins
  when the ribbon has one occurrence; from there the wire runs, without meeting an occurrence of `p` of `Y` again, to
  a leg of a local tensor (a marker, `Record.RunEnd`), and the two legs at the two ends are different. At a leaf of
  the program the wires end at legs of local tensors there.
* `Record.ribbonEnds_children`: at a concatenation or a dual of the program, the parts of the two ends of the ribbon
  that belong to the children are occurrences of the children, on their ribbons; the same holds for their wires.
* `lemma14_40_RB2_concrete`: both at the closed record of the run of `lemma14_17`, at every even datum.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Generic

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **A listed join is a join.** -/
theorem runJoins_of_mem : ∀ (c : CExpr S) (o : ℕ) {x y : ℕ × ℕ}, (x, y) ∈ joinsL ws c o →
    ∃ φ, RunJoins ws c o x y φ
  | .read _, o, x, y, h => by
      simp only [joinsL, List.mem_singleton, Prod.mk.injEq] at h
      exact ⟨false, h.1, h.2, rfl⟩
  | .select ls, o, x, y, h => by
      simp only [joinsL, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, h1, h2⟩ := h
      exact ⟨false, j, hj, h1.symm, h2.symm, rfl⟩
  | .table _ s t, o, x, y, h => by
      simp only [joinsL, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, h1, h2⟩ := h
      exact ⟨false, j, hj, h1.symm, h2.symm, rfl⟩
  | .comp f g, o, x, y, h => by
      simp only [joinsL, List.mem_append] at h
      rcases h with (h | h) | h
      · obtain ⟨φ, hφ⟩ := runJoins_of_mem f o h; exact ⟨φ, Or.inl hφ⟩
      · obtain ⟨φ, hφ⟩ := runJoins_of_mem g _ h; exact ⟨φ, Or.inr (Or.inl hφ)⟩
      · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
        rw [List.getElem?_zip_eq_some] at hk
        obtain ⟨h1, h2⟩ := hk
        simp only [List.getElem?_map, Option.map_eq_some_iff] at h1 h2
        obtain ⟨⟨x', a⟩, hx, rfl⟩ := h1
        obtain ⟨⟨y', b⟩, hy, rfl⟩ := h2
        exact ⟨a != b, Or.inr (Or.inr ⟨k, a, b, hx, hy, rfl⟩)⟩
  | .tensor f g, o, x, y, h => by
      simp only [joinsL, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨φ, hφ⟩ := runJoins_of_mem f o h; exact ⟨φ, Or.inl hφ⟩
      · obtain ⟨φ, hφ⟩ := runJoins_of_mem g _ h; exact ⟨φ, Or.inr hφ⟩
  | .occ _, _, _, _, h => by simp [joinsL] at h
  | .identity _, _, _, _, h => by simp [joinsL] at h
  | .cup _, _, _, _, h => by simp [joinsL] at h
  | .cap _, _, _, _, h => by simp [joinsL] at h

/-- **Two letters joined on a run**, in one direction or the other. -/
def RunJoined (c : CExpr S) (x y : ℕ × ℕ) : Prop := ∃ φ, RunJoins ws c 0 x y φ ∨ RunJoins ws c 0 y x φ

theorem joinAdj_iff (c : CExpr S) (x y : ℕ × ℕ) : JoinAdj (joinsL ws c 0) x y ↔ RunJoined ws c x y := by
  constructor
  · rintro (h | h)
    · obtain ⟨φ, hφ⟩ := runJoins_of_mem ws c 0 h; exact ⟨φ, Or.inl hφ⟩
    · obtain ⟨φ, hφ⟩ := runJoins_of_mem ws c 0 h; exact ⟨φ, Or.inr hφ⟩
  · rintro ⟨φ, h | h⟩
    · exact Or.inl (runJoins_mem ws c 0 h)
    · exact Or.inr (runJoins_mem ws c 0 h)

theorem runLinked_reach {c : CExpr S} {x y : ℕ × ℕ} (h : RunLinked ws c x y) :
    Relation.ReflTransGen (JoinAdj (joinsL ws c 0)) x y := by
  induction h with
  | rel a b hab =>
      obtain ⟨φ, hφ⟩ := hab
      exact Relation.ReflTransGen.single (Or.inl (runJoins_mem ws c 0 hφ))
  | refl => exact Relation.ReflTransGen.refl
  | symm a b _ ih =>
      clear * - ih
      induction ih with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih' => exact Relation.ReflTransGen.head (joinAdj_symm hbc) ih'
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem leaf_eq_of_fst {c : CExpr S} {e e' : ℕ × CExpr S} (he : e ∈ leavesFrom c 0) (he' : e' ∈ leavesFrom c 0)
    (h : e.1 = e'.1) : e = e' := by
  have hnd : ((leavesFrom c 0).map Prod.fst).Nodup := by rw [leavesFrom_fst]; exact List.nodup_range'
  exact List.inj_on_of_nodup_map hnd he he' h

/-- **Distinct occurrences of a node of positive length put a letter at distinct letters of the expression.** -/
theorem occBlock_eq_of_letter {c : CExpr S} {Q : ℕ} (hL : 0 < (ws.word Q).length) {B B' : OccBlock}
    (hB : OccAt ws c Q B) (hB' : OccAt ws c Q B') {p : ℕ} (hp : p < (ws.word Q).length)
    (h : blockLetter ws Q B p = blockLetter ws Q B' p) : B = B' := by
  obtain ⟨e, he, h1, bp, hbp, h2, hk⟩ := hB
  obtain ⟨e', he', h1', bp', hbp', h2', hk'⟩ := hB'
  simp only [blockLetter, Prod.mk.injEq] at h
  obtain ⟨hl, hs⟩ := h
  have hee : e = e' := leaf_eq_of_fst he he' (by rw [h1, h1', hl])
  subst hee
  have hin := portOccs_inside Q bp.2 _ hk
  have hin' := portOccs_inside Q bp'.2 _ hk'
  -- the place of the letter in its port
  have same : bp = bp' → B = B' := by
    intro hbb
    subst hbb
    by_cases hkd : (B.off, B.rev) = (B'.off, B'.rev)
    · simp only [Prod.mk.injEq] at hkd
      cases B; cases B'; simp_all
    · have hdis := portOccs_disjoint Q hL bp.2 _ _ hk hk' hkd
      simp only at hdis
      exfalso
      have hp1 : B.port = B'.port := by rw [← h2, ← h2']
      split_ifs at hs <;> omega
  -- the ports of a leaf are apart
  cases hc : e.2 with
  | table l s t =>
      rw [hc] at hbp hbp'
      simp only [leafPorts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hbp hbp'
      rcases hbp with rfl | rfl <;> rcases hbp' with rfl | rfl
      · exact same rfl
      · exfalso
        simp only at h2 h2' hin hin'
        have := length_portWordAt (ws := ws) s
        split_ifs at hs <;> omega
      · exfalso
        simp only at h2 h2' hin hin'
        have := length_portWordAt (ws := ws) s
        split_ifs at hs <;> omega
      · exact same rfl
  | identity w =>
      rw [hc] at hbp hbp'
      simp only [leafPorts, List.mem_singleton] at hbp hbp'
      exact same (hbp.trans hbp'.symm)
  | cup w =>
      rw [hc] at hbp hbp'
      simp only [leafPorts, List.mem_singleton] at hbp hbp'
      exact same (hbp.trans hbp'.symm)
  | cap w =>
      rw [hc] at hbp hbp'
      simp only [leafPorts, List.mem_singleton] at hbp hbp'
      exact same (hbp.trans hbp'.symm)
  | occ _ => rw [hc] at hbp; simp [leafPorts] at hbp
  | read _ => rw [hc] at hbp; simp [leafPorts] at hbp
  | select _ => rw [hc] at hbp; simp [leafPorts] at hbp
  | comp _ _ => rw [hc] at hbp; simp [leafPorts] at hbp
  | tensor _ _ => rw [hc] at hbp; simp [leafPorts] at hbp

/-- **A step of a ribbon joins the letters `p` of its two occurrences.** -/
theorem chainStep_joined {c : CExpr S} {Q : ℕ} {B B' : OccBlock} (h : ChainStep ws c Q B B') {p : ℕ}
    (hp : p < (ws.word Q).length) : RunJoined ws c (blockLetter ws Q B p) (blockLetter ws Q B' p) := by
  rcases h with ⟨l, s, t, hl, -, -, -, hj⟩ | ⟨T, Sr, hT, hk⟩
  · exact ⟨false, Or.inr (runJoins_of_leaf ws c 0 hl (hj p hp))⟩
  · obtain ⟨k, hx, hy⟩ := hk p hp
    obtain ⟨φ, hφ⟩ := runJoins_of_compPairs ws c 0 hT hx hy
    exact ⟨φ, Or.inl hφ⟩

/-- **A letter of an occurrence is no letter of a local tensor.** -/
theorem occLetter_not_occIdx {c : CExpr S} {Q p : ℕ} {x : ℕ × ℕ} (h : OccLetter ws c Q p x) : ¬ OccIdx c 0 x := by
  rintro ⟨k, hk⟩
  obtain ⟨-, e, he, bp, hbp, kd, -, rfl⟩ := h
  have := leaf_eq_of_fst he hk rfl
  rw [this] at hbp
  simp [leafPorts] at hbp

end Generic

/-! ## At the closed diagram -/

section Closed

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **A letter of a marker on a leg is no occurrence letter of a flattened node.** -/
theorem mkLeaf_not_occ {X : ℕ} (hX : X < Cat.n0 r.program) {u : ℕ × ℕ}
    (hu : MkLeafAt (r := r) (Cat := Cat) (Record.plusTagged Cat K r).2 0 u) (p : ℕ) :
    ¬ OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X p u := by
  obtain ⟨i, j, off, a, ha, hl, -⟩ := hu
  rintro ⟨-, e, he, bp, hbp, kd, hkd, rfl⟩
  have := leaf_eq_of_fst he hl rfl
  rw [this] at hbp
  simp only [PlusCatalogue.legTag, leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
  rcases hbp with rfl | rfl <;> simp [portOccs_leafAddr hX ha] at hkd

/-- **A letter of a marker on a leg is the end of its run there, or is joined to it.** -/
theorem mkLeaf_marker {u : ℕ × ℕ} (hu : MkLeafAt (r := r) (Cat := Cat) (Record.plusTagged Cat K r).2 0 u) :
    Record.RunEnd Cat K r u ∨ ∃ a, Record.RunEnd Cat K r a ∧
      JoinAdj (joinsL (Cat.plusProgram r.program) (Record.plusTagged Cat K r).2 0) u a := by
  obtain ⟨i, j, off, a', ha, hl, h01⟩ := hu
  have hm : (u.1, legCode i j off, (Cat.leafAddr r.program a', true)) ∈ markers (Record.plusTagged Cat K r).2 := by
    simp only [markers, List.mem_filterMap]
    exact ⟨_, hl, by simp [PlusCatalogue.legTag]⟩
  rcases h01 with h0 | h1
  · left
    exact ⟨_, hm, by obtain ⟨u1, u2⟩ := u; simp only at h0 ⊢; rw [h0]⟩
  · right
    refine ⟨(u.1, 0), ⟨_, hm, rfl⟩, Or.inl (runJoins_mem _ _ 0 (φ := false) ?_)⟩
    refine runJoins_of_leaf _ _ 0 hl ?_
    have hw : (portWordAt (Cat.plusProgram r.program) (Cat.leafAddr r.program a', true)).length = 1 := by
      simp [portWordAt, Cat.word_leafAddr r.program a' ha, WordNode.dualWord]
    refine ⟨0, by rw [hw]; omega, ?_, ?_, rfl⟩
    · obtain ⟨u1, u2⟩ := u; simp only at h1 ⊢; rw [h1, hw]
    · simp [tableCont]

/-- **A path without repeats from an occurrence to itself has one element.** -/
theorem length_one_of_ends {α : Type} {l : List α} {a : α} (hn : l.Nodup) (h1 : l.head? = some a)
    (h2 : l.getLast? = some a) : l.length = 1 := by
  match l, hn, h1, h2 with
  | [x], _, _, _ => rfl
  | x :: y :: rest, hn, h1, h2 =>
      exfalso
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      rw [List.getLast?_cons_cons] at h2
      have hm := List.mem_of_getLast? h2
      exact (List.nodup_cons.mp hn).1 hm

/-- **(RB2) at the ends of a ribbon**: the wire of every letter `p` of a flattened node `X` leaves the ribbon of `X`
at each of its two ends, by a join to a letter that is no occurrence letter of `p` (two different joins at a ribbon
of one occurrence), and runs from there to a leg of a local tensor without meeting an occurrence letter of `p` again;
the legs reached from the two ends are different. -/
theorem Record.ribbonEnds_legs (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
    (hA : Record.RunsArcs Cat K r) {X : ℕ} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X)
    {C : Chain} (hC : Record.ChainSpec Cat K r X C) :
    ∀ p < Record.flen Cat K r X, ∃ a b z₁ z₂, a ≠ b ∧ Record.RunEnd Cat K r a ∧ Record.RunEnd Cat K r b ∧
      RunJoined (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (blockLetter (Record.tws Cat K r) X C.2.1 p) z₁ ∧
      RunJoined (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (blockLetter (Record.tws Cat K r) X C.2.2 p) z₂ ∧
      ¬ OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X p z₁ ∧
      ¬ OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X p z₂ ∧ (C.2.1 = C.2.2 → z₁ ≠ z₂) ∧
      Relation.ReflTransGen (fun u v => RunJoined (Record.tws Cat K r) (Record.plusTagged Cat K r).2 u v ∧
        ¬ OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X p u ∧
        ¬ OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X p v) z₁ a ∧
      Relation.ReflTransGen (fun u v => RunJoined (Record.tws Cat K r) (Record.plusTagged Cat K r).2 u v ∧
        ¬ OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X p u ∧
        ¬ OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X p v) z₂ b := by
  intro p hp
  have hB := Record.plusTagged_blk htr r hcov
  obtain ⟨hreg, hDj⟩ := Record.plusTagged_joins htr hl hold hwt hcov hroot hwords
  set ws := Record.tws Cat K r with hws
  set c := (Record.plusTagged Cat K r).2 with hc
  set path := chainPath (Record.pieceBase Cat K r X) C with hpath
  set xs := path.map fun B => blockLetter ws X B p with hxs
  obtain ⟨hh, hlst, hch⟩ := hC.path
  rw [← hpath] at hh hlst hch
  have hocc : ∀ B ∈ path, OccAt ws c X B := fun B hB => (hC.cover B).mpr hB
  have hpne : path ≠ [] := by intro h; rw [h] at hh; simp at hh
  have hne : xs ≠ [] := by simpa [hxs] using hpne
  have hmem : ∀ y, y ∈ xs ↔ OccLetter ws c X p y := by
    intro y
    rw [occLetter_iff]
    constructor
    · intro h
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp h
      exact ⟨hp, B, hocc B hB, rfl⟩
    · rintro ⟨-, B, hB, rfl⟩
      exact List.mem_map.mpr ⟨B, (hC.cover B).mp hB, rfl⟩
  have hnd : xs.Nodup :=
    hC.nodup.map_on fun B hB B' hB' h => occBlock_eq_of_letter ws hL (hocc B hB) (hocc B' hB') hp h
  have hchain : xs.IsChain (JoinAdj (joinsL ws c 0)) := by
    rw [hxs, List.isChain_map]
    refine (List.IsChain.iff_mem.mp hch).imp fun B B' ⟨hB, hB', hadj⟩ => ?_
    have hs : (stepData ws c X B B').isSome = true := hadj
    rcases (stepData_isSome_iff ws hL (hocc B hB) (hocc B' hB')).mp hs with h | h
    · exact (joinAdj_iff ws c _ _).mpr (chainStep_joined ws h hp)
    · exact joinAdj_symm ((joinAdj_iff ws c _ _).mpr (chainStep_joined ws h hp))
  have hhead : xs.head hne = blockLetter ws X C.2.1 p := by
    have : xs.head? = some (blockLetter ws X C.2.1 p) := by rw [hxs, List.head?_map, hh]; rfl
    rw [List.head?_eq_some_head hne] at this
    exact Option.some.inj this
  have hlast : xs.getLast hne = blockLetter ws X C.2.2 p := by
    have : xs.getLast? = some (blockLetter ws X C.2.2 p) := by rw [hxs, List.getLast?_map, hlst]; rfl
    rw [List.getLast?_eq_some_getLast hne] at this
    exact Option.some.inj this
  have hx0 : OccLetter ws c X p (blockLetter ws X C.2.1 p) := (hmem _).mp (hhead ▸ List.head_mem hne)
  obtain ⟨a₀, b₀, hab₀, ha₀, hb₀, hxa, hxb, -⟩ := hA.2.1 _ (runLetter_of_occ ws X c p _ hx0)
  obtain ⟨a, b, z₁, z₂, hab, ha, hb, hz₁, hz₂, hz₁x, hz₂x, h1, hra, hrb⟩ :=
    pathEnds_reach (L := joinsL ws c 0) (D := OccIdx c 0) (Mk := Record.RunEnd Cat K r)
      (MkL := MkLeafAt (r := r) (Cat := Cat) c 0) hne hnd hchain hreg hDj
      (fun u hu => ⟨fun h => mkLeaf_not_occ hX hu p ((hmem u).mp h), mkLeaf_marker hu⟩)
      (fun a ha h => by
        obtain ⟨e, he, rfl⟩ := ha
        obtain ⟨i, j, off, a', u, v, -, hlet, hget, hleaf, -⟩ := blk_marker hB he
        have ha' : a' ∈ Cat.letters := hlet a' (List.mem_of_getElem? hget)
        exact mkLeaf_not_occ hX ⟨i, j, off, a', ha', hleaf, Or.inl rfl⟩ p ((hmem _).mp h))
      (fun v hv => occLetter_not_occIdx ws ((hmem v).mp hv))
      ⟨a₀, b₀, hab₀, ha₀, hb₀, hhead ▸ runLinked_reach ws hxa, hhead ▸ runLinked_reach ws hxb⟩
  have conv : ∀ {z w : ℕ × ℕ}, Relation.ReflTransGen (OffAdj (joinsL ws c 0) xs) z w →
      Relation.ReflTransGen (fun u v => RunJoined ws c u v ∧ ¬ OccLetter ws c X p u ∧ ¬ OccLetter ws c X p v) z w :=
    fun h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ huv ih =>
          obtain ⟨huv, hu, hv⟩ := huv
          exact ih.tail ⟨(joinAdj_iff ws c _ _).mp huv, fun h => hu ((hmem _).mpr h), fun h => hv ((hmem _).mpr h)⟩
  refine ⟨a, b, z₁, z₂, hab, ha, hb, hhead ▸ (joinAdj_iff ws c _ _).mp hz₁, hlast ▸ (joinAdj_iff ws c _ _).mp hz₂,
    fun h => hz₁x ((hmem _).mpr h), fun h => hz₂x ((hmem _).mpr h), fun he => h1 ?_, conv hra, conv hrb⟩
  rw [hxs, List.length_map]
  exact length_one_of_ends hC.nodup hh (he ▸ hlst)

end Closed

/-! ## The children of a concatenation and of a dual -/

section Children

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {wl : ℕ → Word}

/-- **The parts of an occurrence of a concatenation of the program are occurrences of its two children**, and the
part of an occurrence of a dual is an occurrence of its child, read reversed. -/
theorem Record.occAt_children (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)
    (hb : Backward r.program) {q : ℕ} (hq : q < r.program.length) {E : OccBlock}
    (hE : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) E) :
    (∀ a b, r.program.getD q .empty = .cat a b →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program a)
        (subBlock (Record.flen Cat K r (Cat.flatAddr r.program q)) 0 (Record.flen Cat K r (Cat.flatAddr r.program a))
          false E) ∧
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program b)
        (subBlock (Record.flen Cat K r (Cat.flatAddr r.program q)) (Record.flen Cat K r (Cat.flatAddr r.program a))
          (Record.flen Cat K r (Cat.flatAddr r.program b)) false E)) ∧
    (∀ a, r.program.getD q .empty = .dual a →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program a)
        (subBlock (Record.flen Cat K r (Cat.flatAddr r.program q)) 0 (Record.flen Cat K r (Cat.flatAddr r.program a))
          true E)) := by
  have hn0 := n0_eq_flatD (r := r) (Cat := Cat) hf
  have hget : ∀ i, i < (flatD wl r.program).length →
      (Record.tws Cat K r).getD i .empty = (flatD wl r.program).getD i .empty :=
    fun i hi => tws_getD_flatD (K := K) hf (by rw [hn0]; exact hi)
  rw [ha] at hE ⊢
  refine ⟨fun a b hn => ?_, fun a hn => ?_⟩
  · obtain ⟨s, hs, hlt, h2, h0, h1, hla, hlb, -⟩ := flatD_cat wl r.program hb hq hn
    rw [hs] at hE ⊢
    have g2 := (hget (s + 2) hlt).trans h2
    have g0 := (hget s (by omega)).trans h0
    have g1 := (hget (s + 1) (by omega)).trans h1
    have w0 := cat_facts (ws := Record.tws Cat K r) g0
    have w1 := cat_facts (ws := Record.tws Cat K r) g1
    have hlb' : flatAddrD wl r.program b < s + 1 := by omega
    simp only [hla, hlb', lt_irrefl, ↓reduceIte, List.append_nil] at w0 w1
    have s20 : SlotAt (Record.tws Cat K r) (s + 2) s 0 false := Or.inl ⟨s, s + 1, g2, Or.inl ⟨rfl, by omega, rfl, rfl⟩⟩
    have s21 : SlotAt (Record.tws Cat K r) (s + 2) (s + 1) ((Record.tws Cat K r).word s).length false :=
      Or.inl ⟨s, s + 1, g2, Or.inr ⟨rfl, by omega, by simp, rfl⟩⟩
    have s0 : SlotAt (Record.tws Cat K r) s (flatAddrD wl r.program a) 0 false :=
      Or.inl ⟨_, s, g0, Or.inl ⟨rfl, hla, rfl, rfl⟩⟩
    have s1 : SlotAt (Record.tws Cat K r) (s + 1) (flatAddrD wl r.program b) 0 false :=
      Or.inl ⟨_, s + 1, g1, Or.inl ⟨rfl, by omega, rfl, rfl⟩⟩
    have o0 := occAt_subBlock _ s0 (occAt_subBlock _ s20 hE)
    have o1 := occAt_subBlock _ s1 (occAt_subBlock _ s21 hE)
    rw [w0] at o0 o1
    rw [w1] at o1
    constructor
    · convert o0 using 1
      obtain ⟨l, pt, of, rv⟩ := E
      simp only [subBlock, Record.flen]
      cases rv <;> simp
    · convert o1 using 1
      obtain ⟨l, pt, of, rv⟩ := E
      simp only [subBlock, Record.flen]
      cases rv <;> simp <;> omega
  · obtain ⟨s, hs, hlt, h1, h0, hla, -⟩ := flatD_dual wl r.program hb hq hn
    rw [hs] at hE ⊢
    have g1 := (hget (s + 1) hlt).trans h1
    have g0 := (hget s (by omega)).trans h0
    have w0 := cat_facts (ws := Record.tws Cat K r) g0
    have w1 := dual_facts (ws := Record.tws Cat K r) g1
    simp only [hla, lt_irrefl, ↓reduceIte, List.append_nil, show s < s + 1 by omega] at w0 w1
    have s10 : SlotAt (Record.tws Cat K r) (s + 1) s 0 true := Or.inr ⟨g1, by omega, rfl, rfl⟩
    have s0 : SlotAt (Record.tws Cat K r) s (flatAddrD wl r.program a) 0 false :=
      Or.inl ⟨_, s, g0, Or.inl ⟨rfl, hla, rfl, rfl⟩⟩
    have o0 := occAt_subBlock _ s0 (occAt_subBlock _ s10 hE)
    rw [w0] at o0
    have hlen : ((Record.tws Cat K r).word (s + 1)).length = ((Record.tws Cat K r).word (flatAddrD wl r.program a)).length := by
      rw [w1, length_dualWord, w0]
    convert o0 using 1
    obtain ⟨l, pt, of, rv⟩ := E
    simp only [subBlock, Record.flen, hlen]
    cases rv <;> simp

end Children

/-! ## (RB2) at the closed diagram -/

section RB2

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The wires of `X` leave its ribbon at its two ends and end at legs of local tensors** (the conclusion of
`Record.ribbonEnds_legs`): for every letter `p`, a join leaves each end of the ribbon `C` to a letter that is no
occurrence letter of `p` (two different joins when the two ends are one occurrence), and from there the wire reaches
a marker, a leg of a local tensor, without meeting an occurrence letter of `p` again; the two markers are
different. -/
def Record.WiresLeaveRibbon (X : ℕ) (C : Chain) : Prop :=
  ∀ p < Record.flen Cat K r X, ∃ a b z₁ z₂, a ≠ b ∧ Record.RunEnd Cat K r a ∧ Record.RunEnd Cat K r b ∧
    RunJoined (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (blockLetter (Record.tws Cat K r) X C.2.1 p) z₁ ∧
    RunJoined (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (blockLetter (Record.tws Cat K r) X C.2.2 p) z₂ ∧
    ¬ OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X p z₁ ∧
    ¬ OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X p z₂ ∧ (C.2.1 = C.2.2 → z₁ ≠ z₂) ∧
    Relation.ReflTransGen (fun u v => RunJoined (Record.tws Cat K r) (Record.plusTagged Cat K r).2 u v ∧
      ¬ OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X p u ∧
      ¬ OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X p v) z₁ a ∧
    Relation.ReflTransGen (fun u v => RunJoined (Record.tws Cat K r) (Record.plusTagged Cat K r).2 u v ∧
      ¬ OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X p u ∧
      ¬ OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X p v) z₂ b

/-- **The part of an occurrence `E` of a node at a child `Y`**, at the offset `d`, read reversed when `b`, lies on the
ribbon of `Y`: `Y` has a chain, it is the ribbon of `Y`, and the part is one of its occurrences. -/
def Record.PartOnRibbon (n d : ℕ) (b : Bool) (Y : ℕ) (E : OccBlock) : Prop :=
  0 < Record.flen Cat K r Y → ∃ CY, Record.chainOfF Cat K r Y = some CY ∧ Record.ChainSpec Cat K r Y CY ∧
    subBlock n d (Record.flen Cat K r Y) b E ∈ chainPath (Record.pieceBase Cat K r Y) CY

/-- **(RB2) of Lemma 14.40 at a record**: for every node `q` of the program whose string is not empty and every chain
`Ch` of `q`, the chain is the ribbon of `q` (a path of occurrences through every occurrence, consecutive ones joined by
a step: the two sides of a crossing, the two legs of a bend, the two ends of a band), the wires of `q` leave it at its
two ends and end at legs of local tensors, and when `q` is a concatenation or a dual, the parts of the two ends that
belong to its children lie on the ribbons of the children. -/
def Record.RibbonRB2 : Prop :=
  ∀ q < r.program.length, 0 < Record.flen Cat K r (Cat.flatAddr r.program q) →
    ∀ Ch, Record.chainOfF Cat K r (Cat.flatAddr r.program q) = some Ch →
      Record.ChainSpec Cat K r (Cat.flatAddr r.program q) Ch ∧
      Record.WiresLeaveRibbon Cat K r (Cat.flatAddr r.program q) Ch ∧
      (∀ a b, r.program.getD q .empty = .cat a b → ∀ E, E = Ch.2.1 ∨ E = Ch.2.2 →
        Record.PartOnRibbon Cat K r (Record.flen Cat K r (Cat.flatAddr r.program q)) 0 false
          (Cat.flatAddr r.program a) E ∧
        Record.PartOnRibbon Cat K r (Record.flen Cat K r (Cat.flatAddr r.program q))
          (Record.flen Cat K r (Cat.flatAddr r.program a)) false (Cat.flatAddr r.program b) E) ∧
      (∀ a, r.program.getD q .empty = .dual a → ∀ E, E = Ch.2.1 ∨ E = Ch.2.2 →
        Record.PartOnRibbon Cat K r (Record.flen Cat K r (Cat.flatAddr r.program q)) 0 true
          (Cat.flatAddr r.program a) E)

variable {Cat K r}

/-- An occurrence of a node of the program of positive length lies on its ribbon. -/
theorem Record.onRibbon_of_occ (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
    (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program) {a : ℕ} (ha : a < r.program.length)
    {n d : ℕ} {b : Bool} {E : OccBlock}
    (hE : 0 < Record.flen Cat K r (Cat.flatAddr r.program a) →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program a)
        (subBlock n d (Record.flen Cat K r (Cat.flatAddr r.program a)) b E)) :
    Record.PartOnRibbon Cat K r n d b (Cat.flatAddr r.program a) E := by
  intro hL
  obtain ⟨h1, h2⟩ := Record.chainEnds_spec htr hcov hc hinv hflat ha hL
  have hs := h1.mp ⟨_, hE hL⟩
  unfold Record.chainEnds at hs
  obtain ⟨CY, hCY⟩ := Option.isSome_iff_exists.mp (Option.isSome_map.symm.trans hs)
  exact ⟨CY, hCY, h2 CY hCY, ((h2 CY hCY).cover _).mp (hE hL)⟩

theorem backward_children {ws : WordProgram} (hb : Backward ws) {q : ℕ} (hq : q < ws.length) :
    (∀ a b, ws.getD q .empty = .cat a b → a < q ∧ b < q) ∧ (∀ a, ws.getD q .empty = .dual a → a < q) := by
  have := hb q hq
  rw [List.getD_eq_getElem _ _ hq]
  refine ⟨fun a b h => ?_, fun a h => ?_⟩ <;> rw [h] at this <;> exact this

/-- **(RB2) of Lemma 14.40 at the closed record**, with the invariants of the expansion `D⁺`. -/
theorem Record.ribbonRB2_closed {wl : ℕ → Word} (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = []) {root : ℕ}
    (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hb : Backward r.program)
    (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws) :
    Record.RibbonRB2 Cat K r := by
  have hflat := flatTops_flatD Cat wl hf ha r.program
  have hA := (plusRunInvW_closed hc hinv).1
  intro q hq hL Ch hCh
  have hX : Cat.flatAddr r.program q < Cat.n0 r.program := Cat.flatAddr_lt r.program q hq
  have hspec := (Record.chainEnds_spec htr hcov hc hinv hflat hq hL).2 Ch hCh
  have hends : ∀ E, E = Ch.2.1 ∨ E = Ch.2.2 →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) E := by
    rintro E (rfl | rfl)
    · exact (hspec.cover _).mpr (List.mem_of_mem_head? hspec.path.1)
    · exact (hspec.cover _).mpr (List.mem_of_getLast? hspec.path.2.1)
  obtain ⟨hcat, hdual⟩ := backward_children hb hq
  refine ⟨hspec, Record.ribbonEnds_legs htr hl hold hwt hcov hroot hwords hA hX hL hspec, fun a b hn E hE => ?_,
    fun a hn E hE => ?_⟩
  · have ho := (Record.occAt_children hf ha hb hq (hends E hE)).1 a b hn
    have hab := hcat a b hn
    exact ⟨Record.onRibbon_of_occ htr hcov hc hinv hflat (by omega) fun _ => ho.1,
      Record.onRibbon_of_occ htr hcov hc hinv hflat (by omega) fun _ => ho.2⟩
  · have ho := (Record.occAt_children hf ha hb hq (hends E hE)).2 a hn
    exact Record.onRibbon_of_occ htr hcov hc hinv hflat (by have := hdual a hn; omega) fun _ => ho

end RB2

/-! ## At the matrix of the datum -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **(RB2) of Lemma 14.40 at the closed record of the run at the matrix of the datum.** -/
theorem Section14Concrete.ribbonRB2_closed (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) :
    Record.RibbonRB2 (concreteCat X) (recordKit X Cp.tagPeriod) r := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  exact Record.ribbonRB2_closed (wl := (routeBlocks X).wl) (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hinv.typed hplus.covered hlt ⟨hs, ht⟩ hcl
    hplus.runs hinv.backward (fun _ => rfl) (fun _ => rfl)

end Route

/-! ## Along the run of `lemma14_17` -/

/-- **Lemma 14.40 (RB2) at every even datum, along the run of Lemma 14.23** (the run of `lemma14_17`, made by the
clauses `partsEvery` at every entrance of the route with a wire system): at the closed record, on `D⁺`, for every node
of the program whose string is not empty, its chain is its ribbon, along which its wires continue from occurrence to
occurrence through the crossings, the bends and the bands; at the two ends of the ribbon the wires leave it and end at
legs of local tensors (two different legs, reached without meeting the ribbon again), which is all at a leaf of the
program; and at a concatenation or a dual the parts of the two ends that belong to the children lie on the ribbons of
the children, where the same holds for their wires. -/
theorem lemma14_40_RB2_concrete {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀}
    {period : ℕ} (Cy : FramedCyclicPresentation D period) (hev : FramedCyclicPresentation.IsEvenDatum D period)
    (hraw : Cy.HasFiniteRawType) (hroots : D.ConjugationRoots) (E : EvenRouteEntrance D Cy) :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery Cy hev hraw hroots E W).concrete
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        Record.RibbonRB2 (concreteCat E.X) (recordKit E.X Cy.tagPeriod) r := by
  letI := E.nonempty
  intro W
  exact fun x r root h => (partsEvery Cy hev hraw hroots E W).concrete.ribbonRB2_closed h


end SymPlGH.Paper.Section14Record
