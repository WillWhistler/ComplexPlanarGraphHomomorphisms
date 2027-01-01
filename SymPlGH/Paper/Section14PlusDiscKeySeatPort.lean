module

public import SymPlGH.Paper.Section14PlusDiscKeySeatCup

/-!
# The seats of the children of a tensor of maps at its local tensor in its port (Section 14.10, Lemma 14.47)

The local tensor in its port of a tensor of maps is the tensor product of those of its two children. A part that every
cup keeps keeps its factors (`KeptAt.sub_tail`), so at a seat of the local tensor of the node the two children have seats
of their local tensors, the variables of the first before those of the second.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A}

theorem Term.sub_ident_eq_nil {w : List W} : ∀ {q : List Step} {u : Term W A}, (Term.ident w).sub q = some u → q = []
  | [], _, _ => rfl
  | s :: _, _, h => by cases s <;> simp [Term.sub] at h

theorem Term.sub_ident_eq {w : List W} {q : List Step} {u : Term W A} (h : (Term.ident w).sub q = some u) :
    q = [] ∧ u = .ident w := by
  obtain rfl := Term.sub_ident_eq_nil h
  simp only [Term.sub, Option.some.injEq] at h
  exact ⟨rfl, h.symm⟩

mutual
/-- **A part of a part that every cup keeps is kept.** -/
theorem KeptAt.sub_tail : ∀ {d : Disc W A} {P : List Step} {u : Term W A}, KeptAt K d P u →
    ∀ {q : List Step} {u' : Term W A}, u.sub q = some u' → KeptAt K d (P ++ q) u'
  | _, _, _, .lam h, _, _, hq => by
      rw [List.cons_append]; exact .lam (by rw [Term.sub_append _ _ _ _ h]; exact hq)
  | _, _, _, .wrapP, _, _, hq => by
      obtain ⟨rfl, rfl⟩ := Term.sub_ident_eq hq; exact KeptAt.wrapP
  | _, _, _, .wrapChi h, _, _, hq => by
      simp only [List.cons_append]; exact .wrapChi (by rw [Term.sub_append _ _ _ _ h]; exact hq)
  | _, _, _, .wrapD, _, _, hq => by
      obtain ⟨rfl, rfl⟩ := Term.sub_ident_eq hq; exact KeptAt.wrapD
  | _, _, _, .wrapL, _, _, hq => by
      obtain ⟨rfl, rfl⟩ := Term.sub_ident_eq hq; exact KeptAt.wrapL
  | _, _, _, .wrapR, _, _, hq => by
      obtain ⟨rfl, rfl⟩ := Term.sub_ident_eq hq; exact KeptAt.wrapR
  | _, _, _, .bendFrontP, _, _, hq => by
      obtain ⟨rfl, rfl⟩ := Term.sub_ident_eq hq; exact KeptAt.bendFrontP
  | _, _, _, .bendFrontD, _, _, hq => by
      obtain ⟨rfl, rfl⟩ := Term.sub_ident_eq hq; exact KeptAt.bendFrontD
  | _, _, _, .body h, _, _, hq => .body (KeptAtB.sub_tail h hq)
  | _, _, _, .bodyL h, _, _, hq => by rw [List.cons_append]; exact .bodyL (KeptAtB.sub_tail h hq)
  | _, _, _, .wrap h, _, _, hq => by simp only [List.cons_append]; exact .wrap (KeptAt.sub_tail h hq)
  | _, _, _, .pairing h, _, _, hq => by rw [List.cons_append]; exact .pairing (KeptAt.sub_tail h hq)
  | _, _, _, .bendFront h, _, _, hq => by simp only [List.cons_append]; exact .bendFront (KeptAt.sub_tail h hq)

theorem KeptAtB.sub_tail : ∀ {b : Body W A} {P : List Step} {u : Term W A}, KeptAtB K b P u →
    ∀ {q : List Step} {u' : Term W A}, u.sub q = some u' → KeptAtB K b (P ++ q) u'
  | _, _, _, .disc h, _, _, hq => by rw [List.cons_append]; exact .disc (KeptAt.sub_tail h hq)
  | _, _, _, .discR h, _, _, hq => by rw [List.cons_append]; exact .discR (KeptAtB.sub_tail h hq)
  | _, _, _, .legR h, _, _, hq => by rw [List.cons_append]; exact .legR (KeptAtB.sub_tail h hq)
end

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {cands : Bool → List Letter} {r : Record}
  {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}
  {Δr : Disc Letter (Section14Composite.Piece P)} {ext : ExtLetterEs}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r rotD
local notation "𝐤𝐃" => Record.discKeys' Cat K cands r rotD r.rootNode
local notation "𝐋𝐩" => Record.DLinkPort Cat K r (Record.discLeg Cat K r) cands ext Δr
local notation "𝐒𝐞" => Record.ReaderSeat Cat K r (Record.discLeg Cat K r) cands ext Δr 𝐤𝐃 𝐤𝐩

/-- **The seats of the children of a tensor of maps at a seat of its local tensor in its port.** -/
theorem Record.portSeat_child_mtensor (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i o a b : ℕ}
    (he : r.exprs[i]? = some (.mtensor a b)) {Pth : List Step} {t : Term Letter (Section14Composite.Piece P)}
    (hl : 𝐋𝐩 i o Pth t) (hs : Record.DSlicePort Cat r Δr 𝐤𝐃 𝐤𝐩 i Pth t) :
    𝐒𝐞 a (Record.childOff Cat K r i [Step.tens_l] o) ∧ 𝐒𝐞 b (Record.childOff Cat K r i [Step.tens_r] o) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨ht, hkept, hroot⟩ := hl
  have ht' : (Record.partsEnv' Cat K cands r i).port = some t := ht
  rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)] at ht'
  simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht'
  obtain ⟨pa, hpa, pb, hpb, rfl⟩ := ht'
  have ha : a < i := by by_contra h; simp [Record.envParts', h] at hpa
  have hb : b < i := by by_contra h; simp [Record.envParts', h] at hpb
  rw [Record.envParts'_of_lt ha] at hpa
  rw [Record.envParts'_of_lt hb] at hpb
  have hK : (𝐤𝐩 i).port = (𝐤𝐩 a).port ++ (𝐤𝐩 b).port := by
    rw [Record.keyPartsAt_eq he]; simp [nodeDiscKeys, ha, hb]
  have hL : (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).2.2 =
      innerL [Step.tens_l] (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext a
        (Record.childOff Cat K r i [Step.tens_l] o)).2.2 ++
      innerL [Step.tens_r] (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext b
        (Record.childOff Cat K r i [Step.tens_r] o)).2.2 := by
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp [he', ha, hb]
  have hsub : compressedSub (𝐜𝐃) Pth = some (flatten Cat r.program (.tensor pa pb)) :=
    compressedSub_flatten (Cat := Cat) (ws := r.program) (KeptAt.sub hkept)
  obtain ⟨i0, v0, h0⟩ := posAt_of_compressedSub hsub
  have hk0 := hs i0 v0 h0
  have hva : nVars (flatten Cat r.program pa) = (𝐤𝐩 a).port.length := by
    rw [nVars_eq_plusVarCount]; exact Record.plusVarCount_port hrot hpa
  have hbase : ∀ q, compressedBase (𝐜𝐃) (Pth ++ q) 0 =
      compressedBase (flatten Cat r.program (.tensor pa pb)) q (compressedBase (𝐜𝐃) Pth 0) :=
    fun q => compressedBase_append_of _ _ _ _ _ hsub
  have hnil := Record.letterEs'_port_nil (Cat := Cat) (K := K) (r := r) (leg := Record.discLeg Cat K r)
    (cands := cands) (ext := ext)
  refine ⟨Or.inr (Or.inr ⟨Pth ++ [Step.tens_l], pa, ⟨hpa, ?_, fun e he => ?_⟩, ?_⟩),
    Or.inr (Or.inr ⟨Pth ++ [Step.tens_r], pb, ⟨hpb, ?_, fun e he => ?_⟩, ?_⟩)⟩
  · exact KeptAt.sub_tail hkept (by simp [Term.sub])
  · obtain ⟨e0, he0, k1, k2, k3⟩ := hroot (e.1, e.2.1, ([Step.tens_l] ++ e.2.2.1, e.2.2.2))
      (by rw [hL]; exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    refine ⟨e0, he0, ?_, k2, k3⟩
    rw [k1, hnil _ _ e he]; simp
  · intro iD vbD hp m hm
    have hb0 : compressedBase (𝐜𝐃) (Pth ++ [Step.tens_l]) 0 = compressedBase (𝐜𝐃) Pth 0 := by
      rw [hbase]; simp [flatten, compressedBase]
    have hp2 : PosAt (𝐜𝐃) (flatten Cat r.program pa) (compressedBase (𝐜𝐃) (Pth ++ [Step.tens_l]) 0) i0 v0 := by
      rw [hb0]; simpa [flatten] using h0.tens_l
    rw [hp.vb_eq_of_leaf hp2 rfl, hk0 m (by rw [hK, List.length_append]; omega), hK,
      List.getElem?_append_left hm]
  · exact KeptAt.sub_tail hkept (by simp [Term.sub])
  · obtain ⟨e0, he0, k1, k2, k3⟩ := hroot (e.1, e.2.1, ([Step.tens_r] ++ e.2.2.1, e.2.2.2))
      (by rw [hL]; exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    refine ⟨e0, he0, ?_, k2, k3⟩
    rw [k1, hnil _ _ e he]; simp
  · intro iD vbD hp m hm
    have hb0 : compressedBase (𝐜𝐃) (Pth ++ [Step.tens_r]) 0 =
        compressedBase (𝐜𝐃) Pth 0 + leafCount (flatten Cat r.program pa) := by
      rw [hbase]; simp [flatten, compressedBase]
    have hp2 : PosAt (𝐜𝐃) (flatten Cat r.program pb) (compressedBase (𝐜𝐃) (Pth ++ [Step.tens_r]) 0)
        (i0 + nComp (flatten Cat r.program pa)) (v0 + nVars (flatten Cat r.program pa)) := by
      rw [hb0]; simpa [flatten] using h0.tens_r
    rw [hp.vb_eq_of_leaf hp2 rfl, hva, Nat.add_assoc, hk0 _ (by rw [hK, List.length_append]; omega), hK,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

end SymPlGH.Paper.Section14Record
