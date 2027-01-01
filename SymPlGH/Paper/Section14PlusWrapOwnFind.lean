module

public import SymPlGH.Paper.Section14PlusWrapOwnInsert
public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeFirst
public import SymPlGH.Paper.Section14PlusC1BandLook

/-! Reading the oriented letter of a band at the occurrence printed by the geometry. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

private def Stops (p : List Step) : Prop :=
  ∃ q s, s ≠ Step.tens_r ∧ p = q ++ [s]

private theorem Stops.pre {p : List Step} (h : Stops p) (pre : List Step) :
    Stops (pre ++ p) := by
  obtain ⟨q,s,hs,rfl⟩ := h
  exact ⟨pre ++ q, s, hs, List.append_assoc .. |>.symm⟩

private theorem Stops.join {p pre : List Step} (h : p = [] ∨ Stops p) (hp : Stops pre) :
    Stops (pre ++ p) := by
  rcases h with rfl | h
  · simpa using hp
  · exact h.pre _

variable {W A : Type}

mutual
private theorem disc_stops : ∀ (d : Disc W A) {e : Disc W A × List Step}, e ∈ d.family →
    e.2 = [] ∨ Stops e.2
  | .local _ none bd, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl rfl
    · exact Or.inr (body_stops bd he)
  | .local _ (some _) bd, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl rfl
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact Or.inr ((body_stops bd he').pre [Step.compR])
  | .bend _, e, he => by
    obtain rfl := List.mem_singleton.mp he
    exact Or.inl rfl
  | .wrap _ _ _ d, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl rfl
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact Or.inr (Stops.join (pre := wrapStepsT) (disc_stops d he')
        ⟨[Step.compR, Step.compR, Step.tens_r], Step.tens_l, by decide, rfl⟩)
  | .pairing d _ _ _ _, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl rfl
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact Or.inr (Stops.join (pre := [Step.compL]) (disc_stops d he') ⟨[], Step.compL, by decide, rfl⟩)
  | .bendFront _ d _, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl rfl
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact Or.inr (Stops.join (pre := [Step.compR, Step.tens_l]) (disc_stops d he')
        ⟨[Step.compR], Step.tens_l, by decide, rfl⟩)

private theorem body_stops : ∀ (b : Body W A) {e : Disc W A × List Step}, e ∈ b.family → Stops e.2
  | .nil, _, he => by simp [Body.family] at he
  | .disc d b, _, he => by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact Stops.join (pre := [Step.tens_l]) (disc_stops d he') ⟨[], Step.tens_l, by decide, rfl⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact (body_stops b he').pre [Step.tens_r]
  | .leg _ b, _, he => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact (body_stops b he').pre [Step.tens_r]
end

/-- A geometrical position cannot end at a right tensor factor. In particular,
the path of a cup inside a wrap is never itself an entry position. -/
theorem famSized_no_tens_r {κ : Type} {d : Disc W A} {es : List (List Step × List W × κ)}
    (hc : FamCovered d.family es) (hs : FamSized d.family es) {e} (he : e ∈ es) (p : List Step) :
    e.1 ≠ p ++ [Step.tens_r] := by
  let keep : Disc W A × List Step → Bool := fun e => e.1.str.isSome
  have hn := nodup_discPrunedFamily (fun _ => false) d
  rw [discPrunedFamily_nopr] at hn
  have hnd : ((d.family.filter keep).map Prod.snd).Nodup :=
    hn.sublist ((List.filter_sublist (p := keep)).map _)
  have hsub : (d.family.filter keep).map Prod.snd ⊆ es.map Prod.fst := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨he, hkeep⟩ := List.mem_filter.mp he
    obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp hkeep
    obtain ⟨k, hk⟩ := hc e he S hS
    exact List.mem_map.mpr ⟨(e.2, S, k), hk, rfl⟩
  have hlen : (d.family.filter keep).length = es.length := by
    rw [← List.countP_eq_length_filter]
    exact hs
  have hperm := (List.subperm_of_subset hnd hsub).perm_of_length_le
    (by rw [List.length_map, List.length_map, hlen])
  have hm := hperm.mem_iff.mpr (List.mem_map_of_mem (f := Prod.fst) he)
  obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
  intro hh
  have hpath := heq.trans hh
  rcases disc_stops d (List.mem_filter.mp ha).1 with hem | ⟨q,s,hne,he'⟩
  · simp [hem] at hpath
  · rw [he'] at hpath
    exact hne (List.append_inj_right hpath (by simpa using congrArg List.length hpath) |> List.singleton_inj.mp)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- At a wrap the letter at the cup row is the letter of the occurrence, with
the index reversed when the occurrence is oriented backwards. -/
theorem bandLook_of_keyAlong (hshape : ExprsTgtShape r.exprs)
    {u o : ℕ} {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt' Cat leg cands K r u = some Δ)
    (hal : ∀ c ∈ (Record.bandRows Cat K r leg cands u o).1,
      BandKeyAlong Cat K r (Record.wrapEs' Cat K r leg cands u o).1 c)
    {Y : Word} {da : Disc Letter (Piece P)} {p : List Step}
    (hf : (Disc.wrap [] Y (.ident Y) da, p) ∈ Δ.family) {k : OccKey}
    (hk : discKeyAt (Record.wrapKeys' Cat K r leg cands u o) p = some k)
    (hw : Y = portWordAt (Record.tws Cat K r) (k.1, (Record.occOf Cat K r k.2).rev))
    {j : ℕ} (hj : j < Y.length) :
    bandLook (Record.bandRows Cat K r leg cands u o).1 (p ++ [Step.compL, Step.tens_r]) j =
      blockLetter (Record.tws Cat K r) k.1 (Record.occOf Cat K r k.2)
        (if (Record.occOf Cat K r k.2).rev then Y.length - 1 - j else j) := by
  let Q := p ++ [Step.compL, Step.tens_r]
  let rows := (Record.bandRows Cat K r leg cands u o).1
  obtain ⟨c₀, hc₀, hcQ⟩ := (Record.bandRows_complete Cat K r leg cands hshape u o).1 Δ hΔ Q Y (BCup.of_family Δ hf)
  have hfind : (rows.find? fun c => decide (c.1 = Q)).isSome := by
    rw [List.find?_isSome]; exact ⟨c₀, hc₀, by simp [hcQ]⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hfind
  have hQ : c.1 = Q := by simpa using List.find?_some hc
  obtain ⟨e, he, hpath, heq⟩ := hal c (List.mem_of_find?_eq_some hc)
  have hp : e.1 = p := by
    rcases hpath with hpath | hpath
    · have hne := famSized_no_tens_r ((Record.wrapEs'_cover Cat K r leg cands u o).1 Δ hΔ)
        ((Record.wrapEs'_size Cat K r leg cands u o).1 Δ hΔ) he (p ++ [Step.compL])
      apply False.elim
      apply hne
      rw [← hpath, hQ, List.append_assoc]
      rfl
    · exact List.append_cancel_right (hpath.symm.trans hQ)
  obtain ⟨⟨p',k'⟩, hfind', hkey⟩ := Option.map_eq_some_iff.mp hk
  have hp' : p' = p := by simpa using List.find?_some hfind'
  change k' = k at hkey
  subst p' k'
  obtain ⟨a, ha, -, heka⟩ := (Record.mem_wrapKeys' Cat K r leg cands).mp (List.mem_of_find?_eq_some hfind')
  have hae : e = a := List.inj_on_of_nodup_map (Record.wrapEs'_nodup Cat K r leg cands hΔ) he ha
    (hp.trans (congrArg Prod.fst heka).symm)
  have hek : e.2.2 = k := hae.symm ▸ congrArg Prod.snd heka
  rw [hek] at heq
  change bandLook rows Q j = _
  rw [bandLook, hc, Option.map_some, Option.getD_some]
  exact bandKeyStart_letter Cat K r hw heq hj

/-- The orientation convention of `PlusWrapCupLetterOwn`: the index of the
letter is supplied in node order and the program is queried in cup order. -/
theorem bandLook_of_keyAlong_own (hshape : ExprsTgtShape r.exprs)
    {u o : ℕ} {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt' Cat leg cands K r u = some Δ)
    (hal : ∀ c ∈ (Record.bandRows Cat K r leg cands u o).1,
      BandKeyAlong Cat K r (Record.wrapEs' Cat K r leg cands u o).1 c)
    {Y : Word} {da : Disc Letter (Piece P)} {p : List Step}
    (hf : (Disc.wrap [] Y (.ident Y) da, p) ∈ Δ.family) {k : OccKey}
    (hk : discKeyAt (Record.wrapKeys' Cat K r leg cands u o) p = some k)
    (hw : Y = portWordAt (Record.tws Cat K r) (k.1, (Record.occOf Cat K r k.2).rev))
    {j : ℕ} (hj : j < Y.length) :
    bandLook (Record.bandRows Cat K r leg cands u o).1 (p ++ [Step.compL, Step.tens_r])
        (if (Record.occOf Cat K r k.2).rev then Y.length - 1 - j else j) =
      blockLetter (Record.tws Cat K r) k.1 (Record.occOf Cat K r k.2) j := by
  have hi : (if (Record.occOf Cat K r k.2).rev then Y.length - 1 - j else j) < Y.length := by
    split <;> omega
  rw [bandLook_of_keyAlong Cat K r leg cands hshape hΔ hal hf hk hw hi]
  congr 1
  split_ifs <;> omega

end SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Composite
