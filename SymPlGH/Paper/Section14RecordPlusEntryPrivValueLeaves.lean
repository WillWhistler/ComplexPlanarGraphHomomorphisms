module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivValueListP
public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoords
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoMembers

/-!
# The private leaves at the public word nodes and decorations (Section 14.10, Lemma 14.47; Lemma 14.37)

The private oracle reads its leaves off the list of the private values (`leafOfList` of `Record.privValues`), the public
oracle off `Record.publicLeaf`. At a word node of the evaluation expression sent by the site map to a word node of `D⁺`,
the private leaf past the decorated program is the public leaf past the public decorated program
(`privLeaf_member`): the member of the private word node is the public member. At a decoration of a word of the public
decorated program, the two decorated programs have the same decoration node (the private one begins with the
decorated program of `D⁺` relabelled, the public one with the decorated program of `D⁺`), and the two leaves at its
group word are the value of that decoration (`privLeaf_deco`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (X : CompressedExpansion P.R.signature) (slL dlL : ℕ → Bool)
  {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (varOf : ℕ → ℕ)

/-! ## The layout of the decorated programs -/

/-- The decorated program of `D⁺` begins with its empty node. -/
theorem plusDecoProgram_zero (r : Record) : (Record.plusDecoProgram Cat wl K r)[0]? = some .empty := by
  simp [Record.plusDecoProgram, plusDeco, decoFlat]

theorem length_plusDecoProgram_pos (r : Record) : 0 < (Record.plusDecoProgram Cat wl K r).length :=
  (List.getElem?_eq_some_iff.mp (plusDecoProgram_zero Cat wl K r)).1

/-- **The private decorated program begins with the decorated program of `D⁺` relabelled.** -/
theorem privP0I_eq_append (r : Record) :
    ∃ rest, Record.privP0I Cat Ev wl K starts slL dlL varOf r = Record.privPlusDeco Cat wl K varOf r ++ rest := by
  have hp : Record.privPlusDeco Cat wl K varOf r <+: Record.privP0I Cat Ev wl K starts slL dlL varOf r := by
    unfold Record.privP0I Record.privP0C Record.privP0 privDecoProgram privDecoPrefix
    exact ((((List.prefix_append _ _).trans (List.prefix_append _ _)).trans (List.prefix_append _ _)).trans
      (List.prefix_append _ _)).trans (List.prefix_append _ _)
  obtain ⟨rest, hrest⟩ := hp
  exact ⟨rest, hrest.symm⟩

/-- **The public decorated program begins with the decorated program of `D⁺`.** -/
theorem plusP0R_eq_append (r : Record) :
    ∃ rest, Record.plusP0R Cat wl K r = Record.plusDecoProgram Cat wl K r ++ rest :=
  ⟨_, rfl⟩

theorem node_append_left (Q R : DecoProgram) {i : ℕ} (hi : i < Q.length) : (Q ++ R).node i = Q.node i := by
  unfold DecoProgram.node
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- **The two decorated programs have the same decoration nodes** below the length of the decorated program of
`D⁺`. -/
theorem decoOfAddr_privP0I (r : Record) {h : ℕ} (hh0 : 0 < h)
    (hh : h < (Record.plusDecoProgram Cat wl K r).length) :
    decoOfAddr G (Record.privP0I Cat Ev wl K starts slL dlL varOf r) h = decoOfAddr G (Record.plusP0R Cat wl K r) h := by
  have hc : 0 < Fintype.card G := Fintype.card_pos
  set i := (h - 1) / Fintype.card G with hi
  have hil : i < (Record.plusDecoProgram Cat wl K r).length :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hlen := length_privPlusDeco Cat wl K varOf r
  obtain ⟨rq, hq⟩ := privP0I_eq_append Cat Ev wl K starts slL dlL varOf r
  obtain ⟨rp, hp⟩ := plusP0R_eq_append Cat wl K r
  have nq : (Record.privP0I Cat Ev wl K starts slL dlL varOf r).node i = (Record.privPlusDeco Cat wl K varOf r).node i := by
    rw [hq]; exact node_append_left _ _ (by omega)
  have np : (Record.plusP0R Cat wl K r).node i = (Record.plusDecoProgram Cat wl K r).node i := by
    rw [hp]; exact node_append_left _ _ hil
  have hiff := fun g j => getD_privPlusDeco_deco Cat wl K varOf r (h := i) (g := g) (i := j)
  unfold decoOfAddr
  rw [← hi, nq, np]
  unfold DecoProgram.node
  cases hpn : (Record.plusDecoProgram Cat wl K r).getD i .empty with
  | deco g j =>
      rw [(hiff g j).mpr hpn]
  | _ =>
      cases hqn : (Record.privPlusDeco Cat wl K varOf r).getD i .empty with
      | deco g j =>
          have := (hiff g j).mp hqn
          rw [hpn] at this
          cases this
      | _ => rfl

/-! ## The leaves -/

/-- **The private leaf past the decorated program at a word node of the evaluation expression sent by the site map
is the public leaf past the public decorated program**, within the bounds of the two bases of leaves. -/
theorem privLeaf_member (r : Record) (y : List (Fin d)) {e' e : ℕ × ℕ × CExpr P.R.signature}
    (he' : e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hs : Record.privSiteMap Cat Ev K starts r e' = some e) :
    leafOfList hτ.act hτ.mul (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y)
        (e'.1 + (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length) =
      Record.publicLeaf Cat wl K TL hτ code r y (e.1 + Record.publicM Cat wl K r) ∧
    e'.1 + (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length ≤
      (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).length ∧
    e.1 + Record.publicM Cat wl K r ≤ Record.publicN Cat wl K r := by
  have he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 := by
    unfold Record.privSiteMap at hs
    cases h1 : Record.privTagOf Cat Ev K starts r e' with
    | none => rw [h1] at hs; cases hs
    | some τ' =>
        rw [h1, Option.bind_some] at hs
        split at hs
        · cases hs
        · obtain ⟨yy, -, hyy⟩ := Option.bind_eq_some_iff.mp hs
          exact List.mem_of_getElem? hyy
  obtain ⟨hl', -⟩ := getElem_wordNodesFrom _ he'
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom _ he
  have hM : 0 < (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length := by
    obtain ⟨rq, hq⟩ := privP0I_eq_append Cat Ev wl K starts slL dlL varOf r
    rw [hq, List.length_append, length_privPlusDeco]
    have := length_plusDecoProgram_pos Cat wl K r
    omega
  have hMp : 0 < Record.publicM Cat wl K r := by
    unfold Record.publicM Record.plusP0R
    rw [List.length_append]
    have := length_plusDecoProgram_pos Cat wl K r
    omega
  have hlenV : (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).length =
      (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length +
        (wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).length := by
    simp [Record.privValues, valList, Record.privMembers]
  refine ⟨?_, by rw [hlenV]; omega, ?_⟩
  · have hv := privValues_member Cat Ev wl K starts X slL dlL TL hτ code varOf r y e'.1
    rw [privMembers_getD_site Cat Ev K starts (1 : RT.Perms ⋊[actHom hτ.act hτ.mul] G) _ _ r he' hs,
      getD_memberVals Cat K r TL hτ code y _ he] at hv
    unfold leafOfList
    rw [if_neg (by omega), hv]
    unfold Record.publicLeaf
    simp only [if_neg (show e.1 + Record.publicM Cat wl K r ≠ 0 by omega),
      if_neg (show ¬ e.1 + Record.publicM Cat wl K r < Record.publicM Cat wl K r by omega), Nat.add_sub_cancel,
      List.getElem?_eq_getElem hl, hg]
    rfl
  · unfold Record.publicN
    have : e.1 < nWord (Record.plusD Cat K r) := by
      rw [← length_wordNodesFrom (Record.plusD Cat K r)]; exact hl
    omega

/-- **At a decoration of a word of the public decorated program, the two decorated programs have the same decoration
node, within the bounds of the two bases of leaves, and the private and the public leaves at its group word agree.** -/
theorem privLeaf_deco (r : Record) (y : List (Fin d)) {j : ℕ} {b : Bool} {t : DecoLetter}
    (ht : t ∈ decoWordAt (Record.plusP0R Cat wl K r) j b) {h : ℕ} (hh : h ∈ t.2.2) :
    decoOfAddr G (Record.privP0I Cat Ev wl K starts slL dlL varOf r) h = decoOfAddr G (Record.plusP0R Cat wl K r) h ∧
    decoOfAddr G (Record.privP0I Cat Ev wl K starts slL dlL varOf r) h ≤
      (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).length ∧
    decoOfAddr G (Record.plusP0R Cat wl K r) h ≤ Record.publicN Cat wl K r ∧
    leafOfList hτ.act hτ.mul (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y)
        (decoOfAddr G (Record.privP0I Cat Ev wl K starts slL dlL varOf r) h) =
      Record.publicLeaf Cat wl K TL hτ code r y (decoOfAddr G (Record.plusP0R Cat wl K r) h) := by
  have hd := mem_decos_of_decoWordAt _ j b t ht h hh
  obtain ⟨h0, hlt⟩ := Record.decos_plusP0R hd
  have heq := decoOfAddr_privP0I (G := G) Cat Ev wl K starts slL dlL varOf r h0 hlt
  set g := decoOfAddr G (Record.plusP0R Cat wl K r) h with hgdef
  have hlenPD := length_privPlusDeco Cat wl K varOf r
  obtain ⟨rq, hq⟩ := privP0I_eq_append Cat Ev wl K starts slL dlL varOf r
  have hlenQ : (Record.plusDecoProgram Cat wl K r).length ≤ (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length := by
    rw [hq, List.length_append]; omega
  have hlenV : (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length ≤
      (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).length := by
    simp [Record.privValues, valList]
  have hlenP : (Record.plusDecoProgram Cat wl K r).length ≤ Record.publicN Cat wl K r := by
    unfold Record.publicN Record.publicM Record.plusP0R; rw [List.length_append]; omega
  -- the group word of the decoration is `0` or a decoration of the public decorated program
  have hg : g = 0 ∨ (g ∈ (Record.plusP0R Cat wl K r).decos) := by
    rw [hgdef]
    unfold decoOfAddr
    cases hn : (Record.plusP0R Cat wl K r).node ((h - 1) / Fintype.card G) with
    | deco g' j' => exact Or.inr (mem_decos_of_node hn)
    | _ => exact Or.inl rfl
  rw [heq]
  rcases hg with hg0 | hgd
  · rw [hg0]
    refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, ?_⟩
    rw [Record.publicLeaf_zero TL hτ code y]
    rfl
  · obtain ⟨g0, glt⟩ := Record.decos_plusP0R hgd
    refine ⟨rfl, by omega, by omega, ?_⟩
    have hv := privValues_plusDeco Cat Ev wl K starts X slL dlL TL hτ code varOf r y (h := g) (by omega)
    have hdv : (Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y)).getD g 1 =
        Record.decoValD Cat K TL hτ code r y (Record.startValOf Cat K TL hτ code r y) g := by
      simp [Record.decoVals, List.getD_eq_getElem?_getD, glt]
    have hpub := Record.publicLeaf_deco TL hτ code y hgd
    unfold leafOfList
    rw [if_neg (by omega), hv, hdv]
    rw [show Record.startValOf Cat K TL hτ code r y = Record.startValR Cat K TL hτ code r y from rfl, ← hpub]

end SymPlGH.Paper.Section14Record
