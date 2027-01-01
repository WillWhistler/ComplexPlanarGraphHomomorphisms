module

public import SymPlGH.Paper.Section14PlusDiscNodeStepJuxt
public import SymPlGH.Paper.Section14PlusDiscNodeChildExact

/-!
# The step of a juxtaposition and of a tensor product of maps, at their local tensors in their ports (Section 14.10,
Lemma 14.47)

A juxtaposition has no local tensor in its port (`Record.nodeInvPort_juxt`). The local tensor in its port of a tensor
product of maps of the nodes `a` and `b` is the tensor product of those of `a` and `b`, a part kept by every cup; each of
the two stands at its place in the disc of the root with its letter entries (the entries of a local tensor in its port
are at the position `[]`, `Record.letterEs'_port_nil`), and their invariants give the simulation of the tensor
product (`NodeSim.mtensorPort`): `Record.nodeInvPort_mtensor`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A}

mutual
/-- **The first arm of a kept tensor product** is kept at the path followed by `tens_l`. -/
theorem KeptAt.tens_l : ∀ {d : Disc W A} {P : List Step} {u : Term W A}, KeptAt K d P u →
    ∀ {x y : Term W A}, u = .tensor x y → KeptAt K d (P ++ [Step.tens_l]) x
  | _, _, _, .lam h, _, _, he => .lam (by show Term.sub _ (_ ++ _) = _; rw [Term.sub_append _ _ _ _ h, he]; simp [Term.sub])
  | _, _, _, .wrapP, _, _, he => by cases he
  | _, _, _, .wrapChi h, _, _, he => by
      simpa using (KeptAt.wrapChi (K := K) (by rw [Term.sub_append _ _ _ _ h, he]; simp [Term.sub]) :
        KeptAt K _ (Step.compR :: Step.compL :: Step.tens_l :: (_ ++ [Step.tens_l])) _)
  | _, _, _, .wrapD, _, _, he => by cases he
  | _, _, _, .wrapL, _, _, he => by cases he
  | _, _, _, .wrapR, _, _, he => by cases he
  | _, _, _, .bendFrontP, _, _, he => by cases he
  | _, _, _, .bendFrontD, _, _, he => by cases he
  | _, _, _, .body h, _, _, he => .body (KeptAtB.tens_l h he)
  | _, _, _, .bodyL h, _, _, he => .bodyL (KeptAtB.tens_l h he)
  | _, _, _, .wrap h, _, _, he => .wrap (KeptAt.tens_l h he)
  | _, _, _, .pairing h, _, _, he => .pairing (KeptAt.tens_l h he)
  | _, _, _, .bendFront h, _, _, he => .bendFront (KeptAt.tens_l h he)

theorem KeptAtB.tens_l : ∀ {b : Body W A} {P : List Step} {u : Term W A}, KeptAtB K b P u →
    ∀ {x y : Term W A}, u = .tensor x y → KeptAtB K b (P ++ [Step.tens_l]) x
  | _, _, _, .disc h, _, _, he => .disc (KeptAt.tens_l h he)
  | _, _, _, .discR h, _, _, he => .discR (KeptAtB.tens_l h he)
  | _, _, _, .legR h, _, _, he => .legR (KeptAtB.tens_l h he)
end

mutual
/-- **The second arm of a kept tensor product** is kept at the path followed by `tens_r`. -/
theorem KeptAt.tens_r : ∀ {d : Disc W A} {P : List Step} {u : Term W A}, KeptAt K d P u →
    ∀ {x y : Term W A}, u = .tensor x y → KeptAt K d (P ++ [Step.tens_r]) y
  | _, _, _, .lam h, _, _, he => .lam (by show Term.sub _ (_ ++ _) = _; rw [Term.sub_append _ _ _ _ h, he]; simp [Term.sub])
  | _, _, _, .wrapP, _, _, he => by cases he
  | _, _, _, .wrapChi h, _, _, he => by
      simpa using (KeptAt.wrapChi (K := K) (by rw [Term.sub_append _ _ _ _ h, he]; simp [Term.sub]) :
        KeptAt K _ (Step.compR :: Step.compL :: Step.tens_l :: (_ ++ [Step.tens_r])) _)
  | _, _, _, .wrapD, _, _, he => by cases he
  | _, _, _, .wrapL, _, _, he => by cases he
  | _, _, _, .wrapR, _, _, he => by cases he
  | _, _, _, .bendFrontP, _, _, he => by cases he
  | _, _, _, .bendFrontD, _, _, he => by cases he
  | _, _, _, .body h, _, _, he => .body (KeptAtB.tens_r h he)
  | _, _, _, .bodyL h, _, _, he => .bodyL (KeptAtB.tens_r h he)
  | _, _, _, .wrap h, _, _, he => .wrap (KeptAt.tens_r h he)
  | _, _, _, .pairing h, _, _, he => .pairing (KeptAt.tens_r h he)
  | _, _, _, .bendFront h, _, _, he => .bendFront (KeptAt.tens_r h he)

theorem KeptAtB.tens_r : ∀ {b : Body W A} {P : List Step} {u : Term W A}, KeptAtB K b P u →
    ∀ {x y : Term W A}, u = .tensor x y → KeptAtB K b (P ++ [Step.tens_r]) y
  | _, _, _, .disc h, _, _, he => .disc (KeptAt.tens_r h he)
  | _, _, _, .discR h, _, _, he => .discR (KeptAtB.tens_r h he)
  | _, _, _, .legR h, _, _, he => .legR (KeptAtB.tens_r h he)
end

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The parts of a node that is no map of a rotated form**, from the parts of the earlier nodes. -/
theorem Record.partsAt'_of_ne {i : ℕ} {e : ENode} (he : r.exprs[i]? = some e)
    (hne : ∀ tR tL j k, e ≠ .rotMap tR tL j k) :
    Record.partsAt' Cat leg cands K r i = nodeParts Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
      (Record.envParts' Cat leg cands K r i) i e := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq_env Cat leg cands K r i hi, he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (he' ▸ hne)]

/-- A juxtaposition has no local tensor in its port. -/
theorem Record.partsAt'_juxt_port {i a b : ℕ} (he : r.exprs[i]? = some (.juxt a b)) :
    (Record.partsAt' Cat leg cands K r i).port = none := by
  rw [Record.partsAt'_of_ne Cat K r leg cands he (fun _ _ _ _ h => by cases h)]
  rfl

/-- **The local tensor in its port of a tensor product of maps** is the tensor product of those of its two nodes. -/
theorem Record.partsAt'_mtensor_port {i a b : ℕ} (he : r.exprs[i]? = some (.mtensor a b)) (ha : a < i)
    (hb : b < i) :
    (Record.partsAt' Cat leg cands K r i).port = (Record.partsAt' Cat leg cands K r a).port.bind fun pa =>
      (Record.partsAt' Cat leg cands K r b).port.map fun pb => .tensor pa pb := by
  rw [Record.partsAt'_of_ne Cat K r leg cands he (fun _ _ _ _ h => by cases h)]
  simp [nodeParts, Record.envParts', ha, hb]

/-- **The entries of the local tensor in its port of a tensor product of maps**: those of its two nodes, under the
paths of the two arms. -/
theorem Record.letterEs'_mtensor_port (ext : ExtLetterEs) {i a b : ℕ} (he : r.exprs[i]? = some (.mtensor a b))
    (ha : a < i) (hb : b < i) (o : ℕ) :
    (Record.letterEs' Cat K r leg cands ext i o).2.2 =
      innerL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.tens_l] o)).2.2 ++
        innerL [Step.tens_r]
          (Record.letterEs' Cat K r leg cands ext b (Record.childOff Cat K r i [Step.tens_r] o)).2.2 := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he', ha, hb, dite_true]

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐈" => inPC T X (𝐖)
local notation "𝐎" => outPC T X (𝐖)

/-- **A juxtaposition has no local tensor in its port**, so its invariant there holds at no place. -/
theorem Record.nodeInvPort_juxt {i o a b : ℕ} (he : r.exprs[i]? = some (.juxt a b)) :
    Record.NodeInvPort Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth t hlink
  have h := hlink.1
  rw [Record.partsAt'_juxt_port Cat K r leg cands he] at h
  cases h

/-- **The local tensors in their ports of the two nodes of a tensor product of maps** stand at the paths of the two arms
of its local tensor in its port, with their letter entries. -/
theorem Record.dLinkPort_mtensor {i o a b : ℕ} (he : r.exprs[i]? = some (.mtensor a b)) (ha : a < i) (hb : b < i)
    {Pth : List Step} {t : Term Letter (Section14Composite.Piece P)}
    (h : Record.DLinkPort Cat K r leg cands ext Δr i o Pth t) :
    ∃ ta tb, t = .tensor ta tb ∧
      Record.DLinkPort Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o) (Pth ++ [Step.tens_l]) ta ∧
      Record.DLinkPort Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o) (Pth ++ [Step.tens_r]) tb := by
  obtain ⟨hp, hk, hent⟩ := h
  rw [Record.partsAt'_mtensor_port Cat K r leg cands he ha hb] at hp
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
  obtain ⟨pa, hpa, pb, hpb, rfl⟩ := hp
  refine ⟨pa, pb, rfl, ⟨hpa, hk.tens_l rfl, fun e he' => ?_⟩, ⟨hpb, hk.tens_r rfl, fun e he' => ?_⟩⟩
  · have hpos := Record.letterEs'_port_nil a _ e he'
    obtain ⟨e0, h0, hp0, hw0, hk0⟩ := hent (e.1, e.2.1, ([Step.tens_l] ++ e.2.2.1, e.2.2.2)) (by
      rw [Record.letterEs'_mtensor_port Cat K r leg cands ext he ha hb]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he', rfl⟩))
    exact ⟨e0, h0, by rw [hp0]; simp [hpos], hw0, hk0⟩
  · have hpos := Record.letterEs'_port_nil b _ e he'
    obtain ⟨e0, h0, hp0, hw0, hk0⟩ := hent (e.1, e.2.1, ([Step.tens_r] ++ e.2.2.1, e.2.2.2)) (by
      rw [Record.letterEs'_mtensor_port Cat K r leg cands ext he ha hb]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he', rfl⟩))
    exact ⟨e0, h0, by rw [hp0]; simp [hpos], hw0, hk0⟩

/-- **The step of a tensor product of maps at its local tensor in its port**: from the invariants of the local tensors
in the ports of its two nodes, with as many output letters at the local tensor of the first as at its expansion
(`hlen`), the invariant of its local tensor in its port. -/
theorem Record.nodeInvPort_mtensor {i o a b : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.mtensor a b))
    (hlen : ∀ ta, (Record.partsAt' Cat leg cands K r a).port = some ta →
      (outLettersC X (𝐖) (Record.xAt Cat K r a)).length = (outLettersC X (𝐖) (flatten Cat r.program ta)).length)
    (hIa : Record.NodeInvPort Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.NodeInvPort Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr b
      (Record.childOff Cat K r i [Step.tens_r] o)) :
    Record.NodeInvPort Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth t hlink iD vbD lD hD hl
  obtain ⟨ha, hb, hx⟩ := Record.xAt_mtensor hw he
  obtain ⟨ta, tb, rfl, hla, hlb⟩ := Record.dLinkPort_mtensor he ha hb hlink
  have hsub : compressedSub (𝐜𝐃) Pth = some (flatten Cat r.program (.tensor ta tb)) :=
    compressedSub_flatten (Cat := Cat) (ws := r.program) (KeptAt.sub hlink.2.1)
  have hbL : compressedBase (𝐜𝐃) (Pth ++ [Step.tens_l]) 0 = compressedBase (𝐜𝐃) Pth 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsub]; simp [compressedBase, flatten]
  have hbR : compressedBase (𝐜𝐃) (Pth ++ [Step.tens_r]) 0 =
      compressedBase (𝐜𝐃) Pth 0 + leafCount (flatten Cat r.program ta) := by
    rw [compressedBase_append_of _ _ _ _ _ hsub]; simp [compressedBase, flatten]
  have hoL := Record.childOff_tens_l (o := o) hx
  have hoR := Record.childOff_tens_r (o := o) hx
  rw [hx] at hT
  change PosAtL 𝐎 1 (𝐜𝐃) (.tensor (flatten Cat r.program ta) (flatten Cat r.program tb)) _ iD vbD lD at hD
  have hB := hIb _ _ _ (hoR ▸ hT.tens_r) _ _ hlb _ _ _ (hbR ▸ hD.tens_r) hl
  rw [hoR, hbR] at hB
  have hlA : permLift (𝐎 (Record.xAt Cat K r b)) lT = permLift (𝐎 (flatten Cat r.program tb)) lD := by
    rw [hB.2.2, hl]
  have hA := hIa _ _ _ (hoL ▸ hT.tens_l) _ _ hla _ _ _ (hbL ▸ hD.tens_l) hlA
  rw [hoL, hbL] at hA
  have hin : 𝐈 (Record.xAt Cat K r a) = 𝐈 (flatten Cat r.program ta) := by simp only [inPC, hA.2.1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hx]
    exact NodeSim.mtensorPort (ws₀ := r.program) hA.1 hB.1 hA.2.1 (hlen ta hla.1) (by rw [hin, hlA])
      (by rw [hin, hA.2.2, hlA])
  · rw [hx]; show _ ++ _ = _ ++ _; rw [hA.2.1, hB.2.1]
  · rw [hx, outPC_tensor]; show _ = 𝐎 (.tensor _ _); rw [outPC_tensor, hA.2.2, hB.2.2]

end SymPlGH.Paper.Section14Record
