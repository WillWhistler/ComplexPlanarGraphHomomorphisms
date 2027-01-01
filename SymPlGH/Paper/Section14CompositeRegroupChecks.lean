module

public import SymPlGH.Paper.Section14CompositeCupGuard
public import SymPlGH.Paper.Section14RecordMoveShadedLeafRegroupFace

/-!
# The regroupings of a box have their discs (Section 14.10, Lemma 14.43, 'A cup in a front')

The identity on the strings of a list of nodes (`slIdents`) has an identity in its port, with no part, and its items
are the nodes on both sides (`slIdents_port`, `slIdents_legs`). So in a final record the composite of the map of a box
with such identities keeps the disc of its detached tree (`nodeDisc_regroup_detached`), and so does the composite of
the box itself (`nodeDisc_regroup_box`); their cuts are open, so cups placed after them keep them open
(`cutsOpen_chain`), and the second regrouping after the cups keeps the disc as well (`nodeDisc_regroup_out`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}

/-! ## The identities of a regrouping -/

theorem partsAt_of_getElem {Rf : Record} {j : ℕ} {e : ENode} (he : Rf.exprs[j]? = some e) :
    Record.partsAt Cat leg K Rf j = nodeParts Cat Rf.program leg K (Rf.exprLegs K) (Record.gapPlan Cat K Rf)
      (fun i => if i < j then Record.partsAt Cat leg K Rf i else ⟨none, none, none⟩) j e := by
  obtain ⟨hj, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt_eq Cat leg K Rf j hj, he']

theorem slIdents_getElem_tail (g q q' : ℕ) (qs : List ℕ) {k : ℕ} (hk : k < (slIdents (g + 1) (q' :: qs)).length) :
    (slIdents g (q :: q' :: qs))[k + 1]'(by rw [slIdents_split]; simp; omega) = (slIdents (g + 1) (q' :: qs))[k] := by
  simp only [slIdents_split, List.getElem_cons_succ]
  rw [List.getElem_append_left hk]

/-- **The identity on the strings of a list of nodes** has an identity in its port, with no part, and the nodes on
both sides as its items. -/
theorem slIdents_port_legs {Rf : Record} : ∀ (qs : List ℕ) (g : ℕ), qs ≠ [] →
    (∀ k (hk : k < (slIdents g qs).length), Rf.exprs[g + k]? = some (slIdents g qs)[k]) →
    (∃ t, (Record.partsAt Cat leg K Rf (g + (slIdents g qs).length - 1)).port = some t ∧ t.atoms = 0) ∧
      Rf.exprLegs K (g + (slIdents g qs).length - 1) = some (qs.map (Item.node · false), qs.map (Item.node · false))
  | [], _, h, _ => absurd rfl h
  | [q], g, _, hR => by
      have he := hR 0 (by simp [slIdents])
      simp only [slIdents, List.length_singleton, Nat.add_zero, List.getElem_cons_zero] at he ⊢
      rw [show g + 1 - 1 = g by omega]
      refine ⟨⟨_, by rw [partsAt_of_getElem he]; rfl, rfl⟩, ?_⟩
      rw [legs_at_sl K Rf he]; rfl
  | q :: q' :: qs, g, _, hR => by
      set n' := (slIdents (g + 1) (q' :: qs)).length with hn'
      have hlen : (slIdents g (q :: q' :: qs)).length = n' + 2 := by rw [slIdents_split]; simp [hn']
      have hpos : 0 < n' := slIdents_length_pos_rg _ _ (by simp)
      have hR' : ∀ k (hk : k < n'), Rf.exprs[(g + 1) + k]? = some (slIdents (g + 1) (q' :: qs))[k] := by
        intro k hk
        rw [← slIdents_getElem_tail g q q' qs hk, show g + 1 + k = g + (k + 1) by omega]
        exact hR (k + 1) (by omega)
      obtain ⟨⟨t, ht, ht0⟩, hl⟩ := slIdents_port_legs (q' :: qs) (g + 1) (by simp) hR'
      rw [show g + 1 + n' - 1 = g + n' by omega] at ht hl
      have h0 := hR 0 (by omega)
      simp only [slIdents_split, Nat.add_zero, List.getElem_cons_zero] at h0
      have hlast := hR (n' + 1) (by omega)
      have e : (slIdents g (q :: q' :: qs))[n' + 1]'(by omega) = ENode.mtensor g (g + n') := by
        simp only [slIdents_split, List.getElem_cons_succ]
        rw [List.getElem_append_right (by omega)]
        simp [hn']
      rw [e] at hlast
      rw [hlen, show g + (n' + 2) - 1 = g + (n' + 1) by omega]
      refine ⟨⟨.tensor (.ident (Cat.flatW (Rf.program.word q))) t, ?_, by simp [Term.atoms, ht0]⟩, ?_⟩
      · rw [partsAt_of_getElem hlast]
        simp only [nodeParts, if_pos (show g < g + (n' + 1) by omega), if_pos (show g + n' < g + (n' + 1) by omega),
          ht, partsAt_of_getElem h0]
        rfl
      · rw [legs_at_sl K Rf hlast]
        simp only [ENode.legs, if_pos (show g < g + (n' + 1) by omega),
          if_pos (show g + n' < g + (n' + 1) by omega), hl, legs_at_sl K Rf h0]
        simp


/-! ## The regroupings of a box keep their discs, with their cuts open -/

/-- **The identities of a regrouping**, written at the address `g` of a record. -/
def IdentsAt (Rf : Record) (g : ℕ) (qs : List ℕ) : Prop :=
  qs ≠ [] ∧ ∀ k (hk : k < (slIdents g qs).length), Rf.exprs[g + k]? = some (slIdents g qs)[k]

/-- **The regrouping of the map of a box keeps the disc of its detached tree, with its cuts open.** -/
theorem regroup_map_open {Rf : Record} (H : ValueHyps Cat dimE K wk m leg Rf) (hnc : NoColourLegs Cat K Rf)
    (hsh : Record.DetachedShapes Rf) {d a e c g : ℕ} {qs : List ℕ} {t : RTree} {w : ℕ}
    (he : e < Rf.exprs.length) (hn : Rf.exprs[e] = .mcomp a (g + (slIdents g qs).length - 1)) (hae : a < e)
    (hbe : g + (slIdents g qs).length - 1 < e) (hda : d < a)
    (hna : Rf.exprs[a]'(by omega) = .scalar c d) (hnd : Rf.exprs[d]'(by omega) = .detached t w)
    {Δ : Disc Letter (Piece P)} (hΔ : (Record.partsAt Cat leg K Rf d).disc = some Δ) (hI : IdentsAt Rf g qs) :
    Record.partsAt Cat leg K Rf e = discParts Δ ∧
      ∃ S T, Rf.exprLegs K e = some (S, T) ∧ CutsOpen Cat Rf.program (Record.gapOff Cat K Rf) Δ T := by
  obtain ⟨hne, hR⟩ := hI
  obtain ⟨⟨tt, htt, ht0⟩, hlb⟩ := slIdents_port_legs (Cat := Cat) (leg := leg) (K := K) qs g hne hR
  obtain ⟨S, T, hld, -, -, -⟩ := H.typed d (by omega)
  obtain ⟨Se, Te, hle, -, -, -⟩ := H.typed e he
  have hTin : ∀ it ∈ qs.map (Item.node · false), it.InProgram Rf.program := by
    obtain ⟨Sb, Tb, hlb', -, -, hinb⟩ := H.typed (g + (slIdents g qs).length - 1) (by omega)
    rw [hlb] at hlb'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hlb')
    exact fun it hit => hinb it (List.mem_append_right _ hit)
  refine ⟨partsAt_regroup_detached leg H hnc hsh he hn hae hbe hda hna hnd hΔ htt ht0 hld hlb
    (by rw [hle]; rfl) rfl hTin, Se, Te, hle, ?_⟩
  have hla : Rf.exprLegs K a = some (S, T) := by
    rw [exprLegs_eq K Rf a (by omega), hna]
    simp only [ENode.legs, if_pos hda, hld]
  exact cutsOpen_regroup leg H he hn hae hbe hla hlb hle rfl
    (detachedAt_placeAt leg H hnc hsh (by omega) hnd hΔ hld)

/-- **The regrouping of a box keeps its disc, with its cuts open**: the box is the map, a fixed scalar times
`φ_ψ`, applied to a node with a local tensor in its port. -/
theorem regroup_box_open {Rf : Record} (H : ValueHyps Cat dimE K wk m leg Rf) (hnc : NoColourLegs Cat K Rf)
    (hsh : Record.DetachedShapes Rf) {d mm z a e c g : ℕ} {qs : List ℕ} {t : RTree} {w : ℕ}
    (he : e < Rf.exprs.length) (hn : Rf.exprs[e] = .mcomp a (g + (slIdents g qs).length - 1)) (hae : a < e)
    (hbe : g + (slIdents g qs).length - 1 < e) (hma : mm < a) (hza : z < a) (hdm : d < mm)
    (hnap : Rf.exprs[a]'(by omega) = .apply mm z) (hna : Rf.exprs[mm]'(by omega) = .scalar c d)
    (hnd : Rf.exprs[d]'(by omega) = .detached t w)
    {Δ : Disc Letter (Piece P)} (hΔ : (Record.partsAt Cat leg K Rf d).disc = some Δ)
    {l : Term Letter (Piece P)} (hz : (Record.partsAt Cat leg K Rf z).port = some l) (hpos : 0 < l.atoms)
    (hI : IdentsAt Rf g qs) :
    Record.partsAt Cat leg K Rf e =
        discParts (.local (l.src (plusKinds Cat Rf.program)) (some l) (.disc Δ .nil)) ∧
      ∃ S T, Rf.exprLegs K e = some (S, T) ∧ CutsOpen Cat Rf.program (Record.gapOff Cat K Rf)
        (.local (l.src (plusKinds Cat Rf.program)) (some l) (.disc Δ .nil)) T := by
  obtain ⟨hne, hR⟩ := hI
  obtain ⟨⟨tt, htt, ht0⟩, hlb⟩ := slIdents_port_legs (Cat := Cat) (leg := leg) (K := K) qs g hne hR
  obtain ⟨S, T, hld, -, -, -⟩ := H.typed d (by omega)
  obtain ⟨Sa, Ta, hla, -, -, -⟩ := H.typed a (by omega)
  obtain ⟨Se, Te, hle, -, -, -⟩ := H.typed e he
  have hTin : ∀ it ∈ qs.map (Item.node · false), it.InProgram Rf.program := by
    obtain ⟨Sb, Tb, hlb', -, -, hinb⟩ := H.typed (g + (slIdents g qs).length - 1) (by omega)
    rw [hlb] at hlb'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hlb')
    exact fun it hit => hinb it (List.mem_append_right _ hit)
  have hk := partsAt_regroup_box leg H hnc hsh he hn hae hbe hma hza hdm hnap hna hnd hΔ hz hpos htt ht0 hld hla hlb
    (by rw [hle]; rfl) rfl hTin
  refine ⟨hk, Se, Te, hle, ?_⟩
  -- the legs of the box are those of the detached tree
  have hlm : Rf.exprLegs K mm = some (S, T) := by
    rw [exprLegs_eq K Rf mm (by omega), hna]
    simp only [ENode.legs, if_pos hdm, hld]
  have hTa : Ta = T := by
    have hL := exprLegs_eq K Rf a (by omega)
    rw [hla, hnap] at hL
    simp only [ENode.legs, if_pos hza, if_pos hma, hlm] at hL
    revert hL
    rcases Rf.exprLegs K z with _ | x
    · simp
    · simp only [Option.bind_some]
      split_ifs
      · intro hL; exact (Prod.mk.inj (Option.some.inj hL)).2
      · simp
  subst hTa
  have hfl := front_len_partsAt leg H hnc (by omega) hΔ hld
  refine cutsOpen_regroup leg H he hn hae hbe hla hlb hle rfl ?_
  intro g' hg k hk'
  refine placeable_local_single _ _ ?_ (detachedAt_placeAt leg H hnc hsh (by omega) hnd hΔ hld g' hg k hk')
  rw [hfl, hk']; exact flatW_take_len_le _ _

/-- **A chain of cups placed after a node**: the node itself, or a cup placed after a node of the chain. -/
inductive PlaceChain (Rf : Record) (a₀ : ℕ) : ℕ → Prop
  | base : PlaceChain Rf a₀ a₀
  | step {j p a i : ℕ} : Rf.exprs[j]? = some (.placeCup p a i) → a < j → PlaceChain Rf a₀ a → PlaceChain Rf a₀ j

/-- **Cups placed after a node whose cuts are open keep its cuts open**, and the nodes have their discs. -/
theorem cutsOpen_chain {Rf : Record} (H : ValueHyps Cat dimE K wk m leg Rf) (hnc : NoColourLegs Cat K Rf) {a₀ : ℕ}
    (h₀ : ∃ Δ, (Record.partsAt Cat leg K Rf a₀).disc = some Δ ∧
      ∃ S T, Rf.exprLegs K a₀ = some (S, T) ∧ CutsOpen Cat Rf.program (Record.gapOff Cat K Rf) Δ T)
    {a : ℕ} (hc : PlaceChain Rf a₀ a) :
    ∃ Δ, (Record.partsAt Cat leg K Rf a).disc = some Δ ∧
      ∃ S T, Rf.exprLegs K a = some (S, T) ∧ CutsOpen Cat Rf.program (Record.gapOff Cat K Rf) Δ T := by
  induction hc with
  | base => exact h₀
  | @step j p a i hj haj _ ih =>
      obtain ⟨Δ, hΔ, S, T, hl, hco⟩ := ih
      obtain ⟨hjl, hje⟩ := List.getElem?_eq_some_iff.mp hj
      obtain ⟨Sj, Tj, hlj, -, -, -⟩ := H.typed j hjl
      obtain ⟨Δ', hΔ', hco'⟩ := cutsOpen_placeCup leg H hnc hjl hje haj hl hlj hΔ hco
      exact ⟨Δ', hΔ', Sj, Tj, hlj, hco'⟩

/-- **The second regrouping of a box, after the cups of the removed crossings, keeps its disc.** -/
theorem regroup_out_keep {Rf : Record} (H : ValueHyps Cat dimE K wk m leg Rf) (hnc : NoColourLegs Cat K Rf)
    {a₀ a e g : ℕ} {qs : List ℕ}
    (h₀ : ∃ Δ, (Record.partsAt Cat leg K Rf a₀).disc = some Δ ∧
      ∃ S T, Rf.exprLegs K a₀ = some (S, T) ∧ CutsOpen Cat Rf.program (Record.gapOff Cat K Rf) Δ T)
    (hc : PlaceChain Rf a₀ a) (he : e < Rf.exprs.length)
    (hn : Rf.exprs[e] = .mcomp a (g + (slIdents g qs).length - 1)) (hae : a < e)
    (hbe : g + (slIdents g qs).length - 1 < e) (hI : IdentsAt Rf g qs) :
    ∃ Δ, (Record.partsAt Cat leg K Rf a).disc = some Δ ∧ Record.partsAt Cat leg K Rf e = discParts Δ := by
  obtain ⟨hne, hR⟩ := hI
  obtain ⟨⟨tt, htt, ht0⟩, hlb⟩ := slIdents_port_legs (Cat := Cat) (leg := leg) (K := K) qs g hne hR
  obtain ⟨Δ, hΔ, S, T, hl, hco⟩ := cutsOpen_chain H hnc h₀ hc
  obtain ⟨Se, Te, hle, -, -, -⟩ := H.typed e he
  exact ⟨Δ, hΔ, partsAt_regroup_open leg H hnc he hn hae hbe hΔ htt ht0 hl hlb (by rw [hle]; rfl) rfl hco⟩

end SymPlGH.Paper.Section14Composite
