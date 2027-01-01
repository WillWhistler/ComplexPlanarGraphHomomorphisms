module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotEntries
public import SymPlGH.Paper.Section14PlusDiscLetterMapApartRoot

/-!
# Disjointness of the six port tables of the map of a rotated form

The dual identities are cut into one window per wrap. Empty ports give
empty windows. Each table retains its own leaf interval, so the side
tables and the entries of the child can be inserted between them.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

private theorem rotWindow_end_le (ls : List ℕ) {i j : ℕ} (h : i < j) :
    (ls.take i).sum + ls.getD i 0 ≤ (ls.take j).sum := by
  induction ls generalizing i j with
  | nil => simp
  | cons a ls ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.take_succ_cons, List.getD_cons_succ, List.sum_cons]
        have := ih (Nat.lt_of_succ_lt_succ h)
        omega

/-- The successive windows of an identity table cover disjoint sets of letters. -/
theorem rotIdentWindows_apart (ls : List ℕ) (o n : ℕ) (path : ℕ → List Step) :
    InvL extCov ((List.range n).map fun t => partL (path t) o
      (.idents ls (ls.take t).sum (some ((ls.take t).sum + ls.getD t 0)))) o ls.length := by
  refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp ?_), ?_⟩
  · intro i j hij x hx
    simp only [partL, entryCovers] at hx
    obtain ⟨⟨_, g, hg, hw⟩, _, g', hg', hw'⟩ := hx
    have he : g = g' := Option.some.inj (hg.symm.trans hg')
    have := rotWindow_end_le ls hij
    simp [winOK] at hw hw' this
    omega
  · intro e he x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp he
    exact covers_idents hx

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {α β : Type} (oR : Option α) (oL : Option β) (ss : List (Option (RotSide P) × Option (RotSide P)))
  (Qp Pp Rest : List (ℕ × Bool)) (oCq oP₁ oQ oP oD oR' : ℕ)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐥" => cupGroupLens (𝐖) Qp
local notation "𝐤" => rotCupKey oR oL ss (𝐥)
local notation "𝐛" => (𝐥).sum + 1
local notation "𝐂" => leafCount (Cat.cupPorts ws Qp)
local notation "𝐏" => leafCount (Cat.idPorts ws Pp)
local notation "𝐐" => leafCount (Cat.idPorts ws Qp)
local notation "𝐃" => leafCount (Cat.capPorts ws Pp)
local notation "𝐑" => leafCount (Cat.idPorts ws (Rest ++ Pp))
local notation "𝐄" => rotPortEntries Cat ws oR oL ss Qp Pp Rest oCq oP₁ oQ oP oD oR'

/-- The individual intervals of the six summands of rotPortEntries. -/
structure RotPortInv (extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop) : Prop where
  cups : InvL extCov (idxEntries oCq 𝐂 (𝐛) (cupGroupIndex (𝐥) oCq) (𝐤)) oCq 𝐂
  ports₁ : InvL extCov (idxEntries oP₁ 𝐏 (𝐛) (fun x => identsLetter (portLens (𝐖) Pp) (x.1 - oP₁) x.2)
    (fun i => 𝐤 ((𝐥).sum - 1 - i))) oP₁ 𝐏
  q : InvL extCov ((List.range Qp.length).map fun t =>
    partL (rotWrapPath oR oL ss t ++ [Step.compR, Step.compR, Step.tens_l]) oQ
      (.idents (𝐥) ((𝐥).take t).sum (some (((𝐥).take t).sum + (𝐥).getD t 0)))) oQ 𝐐
  p : InvL extCov (idxEntries oP 𝐏 (𝐛) (fun x => identsLetter (portLens (𝐖) Pp) (x.1 - oP) x.2)
    (fun i => 𝐤 ((𝐥).sum - 1 - i))) oP 𝐏
  caps : InvL extCov (idxEntries oD 𝐃 (𝐛) (capGroupIndex (portLens (𝐖) Pp) oD)
    (rotCapKey Cat ws (leafPorts Cat ws (Cat.pws ws Pp)))) oD 𝐃
  front : InvL extCov [partL [] oR' (.front (portLens (𝐖) (Rest ++ Pp)) 0 0 none)] oR' 𝐑

/-- The six disjointness proofs need no assumptions on offsets or port widths. -/
theorem rotPortEntries_inv
    (hext : ∀ o p dl dp x, extCov o rotOneTag [p,dl,dp] x → x = (o,p)) :
    RotPortInv Cat ws oR oL ss Qp Pp Rest oCq oP₁ oQ oP oD oR' extCov where
  cups := idxEntries_apart hext _ _ _ _ _
  ports₁ := idxEntries_apart hext _ _ _ _ _
  q := by
    apply (rotIdentWindows_apart (extCov := extCov) (𝐥) oQ Qp.length
      (fun t => rotWrapPath oR oL ss t ++ [Step.compR, Step.compR, Step.tens_l])).mono le_rfl
    rw [cupGroupLens, List.length_map]
    exact Nat.add_le_add_left (length_le_leafCount_idPorts Cat ws Qp) _
  p := idxEntries_apart hext _ _ _ _ _
  caps := idxEntries_apart hext _ _ _ _ _
  front := by
    refine InvL.single (fun x hx => ?_)
    have h := covers_front hx
    rw [portLens, List.length_map] at h
    have := length_le_leafCount_idPorts Cat ws (Rest ++ Pp)
    omega

variable {Cat ws oR oL ss Qp Pp Rest oCq oP₁ oQ oP oD oR'}

/-- The coverage lies in the union of the six actual intervals, excluding the gaps. -/
theorem RotPortInv.covers
    (h : RotPortInv Cat ws oR oL ss Qp Pp Rest oCq oP₁ oQ oP oD oR' extCov)
    {e : LetterEntry} (he : e ∈ 𝐄) {x : ℕ × ℕ} (hx : entryCovers extCov e x) :
    (oCq ≤ x.1 ∧ x.1 < oCq + 𝐂) ∨ (oP₁ ≤ x.1 ∧ x.1 < oP₁ + 𝐏) ∨
    (oQ ≤ x.1 ∧ x.1 < oQ + 𝐐) ∨ (oP ≤ x.1 ∧ x.1 < oP + 𝐏) ∨
    (oD ≤ x.1 ∧ x.1 < oD + 𝐃) ∨ (oR' ≤ x.1 ∧ x.1 < oR' + 𝐑) := by
  simp only [rotPortEntries, List.mem_append, or_assoc] at he
  exact he.imp (fun he => h.cups.2 e he x hx) fun he =>
    he.imp (fun he => h.ports₁.2 e he x hx) fun he =>
    he.imp (fun he => h.q.2 e he x hx) fun he =>
    he.imp (fun he => h.p.2 e he x hx) fun he =>
    he.imp (fun he => h.caps.2 e he x hx) (fun he => h.front.2 e he x hx)

/-- Assemble the ordered intervals. Their gaps may contain the sides and the child map. -/
theorem RotPortInv.apart
    (h : RotPortInv Cat ws oR oL ss Qp Pp Rest oCq oP₁ oQ oP oD oR' extCov)
    (h₁ : oCq + 𝐂 ≤ oP₁) (h₂ : oP₁ + 𝐏 ≤ oQ) (h₃ : oQ + 𝐐 ≤ oP)
    (h₄ : oP + 𝐏 ≤ oD) (h₅ : oD + 𝐃 ≤ oR') :
    InvL extCov 𝐄 oCq (oR' + 𝐑 - oCq) := by
  have hA := h.cups.append h.ports₁ (Or.inl h₁) (lo := oCq) (len := oP₁ + 𝐏 - oCq)
    ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
  have hB := hA.append h.q (Or.inl (by omega)) (lo := oCq) (len := oQ + 𝐐 - oCq)
    ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
  have hC := hB.append h.p (Or.inl (by omega)) (lo := oCq) (len := oP + 𝐏 - oCq)
    ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
  have hD := hC.append h.caps (Or.inl (by omega)) (lo := oCq) (len := oD + 𝐃 - oCq)
    ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
  exact hD.append h.front (Or.inl (by omega)) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩


end SymPlGH.Paper.Section14Composite
