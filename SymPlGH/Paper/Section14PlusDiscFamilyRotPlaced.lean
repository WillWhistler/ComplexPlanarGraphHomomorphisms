module

public import SymPlGH.Paper.Section14PlusDiscLetterPlace
public import SymPlGH.Paper.Section14PlusDiscRotEntries
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupBounds
public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupSrc
public import SymPlGH.Paper.Section14PlusDiscFamilyRotKeys

/-! Placement of the port entries in the disc with seams of a rotated form. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Decorations

section Kept
variable {W A : Type} {K : Kinds W A} {q : List Step} {u : Term W A}

mutual
/-- A part preserved by every insertion remains so inside any disc of the family. -/
theorem FamDiscAt.kept : ∀ {d : Disc W A} {p : List Step} {d' : Disc W A},
    FamDiscAt d p d' → KeptAt K d' q u → KeptAt K d (p ++ q) u
  | _, _, _, .self, h => h
  | _, _, _, .body g, h => .body (FamDiscAtB.kept g h)
  | _, _, _, .bodyL g, h => .bodyL (FamDiscAtB.kept g h)
  | _, _, _, .wrap g, h => .wrap (FamDiscAt.kept g h)
  | _, _, _, .pairing g, h => .pairing (FamDiscAt.kept g h)
  | _, _, _, .bendFront g, h => .bendFront (FamDiscAt.kept g h)

theorem FamDiscAtB.kept : ∀ {b : Body W A} {p : List Step} {d' : Disc W A},
    FamDiscAtB b p d' → KeptAt K d' q u → KeptAtB K b (p ++ q) u
  | _, _, _, .disc g, h => .disc (FamDiscAt.kept g h)
  | _, _, _, .discR g, h => .discR (FamDiscAtB.kept g h)
  | _, _, _, .legR g, h => .legR (FamDiscAtB.kept g h)
end

end Kept

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))

set_option quotPrecheck false
set_option hygiene false
local notation "𝔻" => Disc Letter (Piece P)
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐏" => Cat.ports ws c₁
local notation "𝐐" => dualPorts (𝐏)
local notation "𝐥" => cupGroupLens (𝐖) (𝐐)
local notation "𝐃" => rotDisc' Cat ws oR oL ss c₁ c₂ dJ

theorem rotPlaced_incl {Δ d : 𝔻} {p : List Step} (h : FamDiscAt Δ p d) :
    FamDiscAt (inclR oR oL (inclL Cat oR oL Δ)) (inclPre oR ++ inclPre oL ++ p) d := by
  cases oR <;> cases oL
  · exact h
  · exact .bodyL (.disc h)
  · exact .bodyL (.disc h)
  · exact .bodyL (.disc (.bodyL (.disc h)))

theorem rotPlaced_seam (s : Option (RotSide P) × Option (RotSide P))
    {Δ d : 𝔻} {p : List Step} (h : FamDiscAt Δ p d) :
    FamDiscAt (seamDisc Cat oR oL s Δ) (seamPre s ++ p) d := by
  obtain ⟨sR,sL⟩ := s
  cases sR <;> cases sL
  · exact h
  · exact .bodyL (.disc (.bodyL (.disc h)))
  · exact .bodyL (.disc (.bodyL (.disc h)))
  · exact .bodyL (.disc (.bodyL (.disc (.bodyL (.disc (.bodyL (.disc h)))))))

theorem rotPlaced_wraps (Δ : 𝔻) (D : List (ℕ × Bool)) {t : ℕ} (ht : t < D.length) :
    ∃ q δ, FamDiscAt (rotWraps' Cat ws oR oL ss D Δ) (seamWrapSteps ss t)
      (rotWrap Cat ws oR oL q δ) := by
  induction D generalizing ss t with
  | nil => simp at ht
  | cons q qs ih =>
    cases qs with
    | nil =>
      have : t = 0 := by simpa using ht
      subst t
      exact ⟨q, Δ, .self⟩
    | cons p ps =>
      rw [rotWraps']
      cases t with
      | zero => exact ⟨q, _, .self⟩
      | succ t =>
        obtain ⟨q',δ,h⟩ := ih ss.tail (Nat.lt_of_succ_lt_succ ht)
        rw [seamWrapSteps, List.append_assoc]
        exact ⟨q', δ, .wrap (rotPlaced_seam Cat oR oL _ h)⟩

variable (c₁ c₂ : List Item) (dJ : 𝔻)

/-- Every dual port has its wrap in the disc family at the given path. -/
theorem rotPlaced_path {t : ℕ} (ht : t < (𝐐).length) :
    ∃ q δ, FamDiscAt (𝐃) (rotWrapPath oR oL ss t) (rotWrap Cat ws oR oL q δ) := by
  have ht' : t < (rotPorts Cat ws c₁).length := by
    unfold rotPorts
    split
    · rename_i h
      rw [h] at ht
      exact (Nat.not_lt_zero _ ht).elim
    · exact ht
  obtain ⟨q,δ,h⟩ := rotPlaced_wraps Cat ws oR oL ss (adjL Cat oR oL (adjR Cat oR oL dJ)) _ ht'
  exact ⟨q,δ,.pairing (rotPlaced_incl Cat oR oL h)⟩

variable (K : RecordKit) (r : Record)
  {extOK : ℕ → ℕ → List ℕ → Term Letter (Piece P) → Prop}
  (hext : ∀ o p dl dp a, extOK o rotOneTag [p,dl,dp] (.atom a))

local notation "𝐎" => okD Cat K r extOK
local notation "𝐄" => EntPlaced (𝐊) isDiscL (𝐎) (𝐃)

include hext in
private theorem rotPlaced_atom {d : 𝔻} {u : Piece P} {path : List Step}
    (ha : (d.term (𝐊)).sub path = some (.atom u)) (o p dl dp : ℕ) :
    EntPlaced (𝐊) isDiscL (𝐎) d (partL path o (.ext rotOneTag [p,dl,dp])) := by
  refine ⟨.atom u, ha, ?_, Or.inl ?_⟩
  · exact ⟨hext o p dl dp u, fun _ he => by cases he⟩
  · exact Or.inl ⟨u, rfl⟩

include hext in
private theorem rotPlaced_cup {j : ℕ} (hj : j < (𝐥).sum) (o p dl dp : ℕ) :
    𝐄 (partL (rotCupKey oR oL ss (𝐥) j).1 o (.ext rotOneTag [p,dl,dp])) := by
  have ht : (lensSplit (𝐥) j).1 < (𝐐).length := by
    simpa only [cupGroupLens, List.length_map] using (lensSplit_active hj).1
  obtain ⟨q,δ,h⟩ := rotPlaced_path Cat ws oR oL ss c₁ c₂ dJ ht
  apply rotPlaced_atom Cat ws K r hext (u := (𝐊).cup (Cat.pws ws [q]))
  rw [rotCupKey]
  dsimp only
  rw [Term.sub_append _ _ _ _ (FamDiscAt.sub (K := 𝐊) h)]
  rfl

private theorem rotPlaced_ids {t : ℕ} (ht : t < (𝐐).length) (o lo : ℕ) (hi : Option ℕ) :
    𝐄 (partL (rotWrapPath oR oL ss t ++ [.compR, .compR, .tens_l]) o (.idents (𝐥) lo hi)) := by
  obtain ⟨q,δ,h⟩ := rotPlaced_path Cat ws oR oL ss c₁ c₂ dJ ht
  have hk : KeptAt (𝐊) (𝐃) (rotWrapPath oR oL ss t ++ [.compR, .compR, .tens_l])
      (.ident (Cat.pws ws [q])) := h.kept .wrapL
  exact ⟨_, hk.sub, ⟨_, rfl⟩, Or.inr hk⟩

include hext in
private theorem rotPlaced_rev {o n b : ℕ} {e : LetterEntry}
    (he : e ∈ idxEntries o n b (fun x => identsLetter (portLens (𝐖) (𝐏)) (x.1 - o) x.2)
      (fun i => rotCupKey oR oL ss (𝐥) ((𝐥).sum - 1 - i))) : 𝐄 e := by
  obtain ⟨x, j, hx, rfl⟩ := idxEntries_one he
  have hj : j < (𝐥).sum := by
    change j < (portLens (𝐖) (dualPorts (𝐏))).sum
    rw [portLens_dualPorts, List.sum_reverse]
    exact (identsLetter_bounds hx).2
  exact rotPlaced_cup Cat ws oR oL ss c₁ c₂ dJ K r hext (j := (𝐥).sum - 1 - j)
    (by omega) _ _ _ _

include hext in
/-- Every port entry of the expansion is placed in the actual rotated disc, including
zero-width ports and the empty list of ports. -/
theorem rotPortEntries_placed (oCq oP₁ oQ oP oD oR' : ℕ) :
    ∀ e ∈ rotPortEntries Cat ws oR oL ss (𝐐) (𝐏) (Cat.ports ws c₂)
      oCq oP₁ oQ oP oD oR', 𝐄 e := by
  intro e he
  simp only [rotPortEntries, List.append_assoc, List.mem_append, List.mem_singleton] at he
  rcases he with he | he | he | he | he | rfl
  · obtain ⟨x,j,hx,rfl⟩ := idxEntries_one he
    exact rotPlaced_cup Cat ws oR oL ss c₁ c₂ dJ K r hext (cupGroupIndex_bounds hx).2.2 _ _ _ _
  · exact rotPlaced_rev Cat ws oR oL ss c₁ c₂ dJ K r hext he
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    exact rotPlaced_ids Cat ws oR oL ss c₁ c₂ dJ K r (List.mem_range.mp ht) _ _ _
  · exact rotPlaced_rev Cat ws oR oL ss c₁ c₂ dJ K r hext he
  · obtain ⟨x,j,_,rfl⟩ := idxEntries_one he
    apply rotPlaced_atom Cat ws K r hext
    rfl
  · exact entPlaced_disc (K := 𝐊) (isDisc := isDiscL) (ok := 𝐎)
      (p := .front _ 0 0 none) rfl .self trivial


end SymPlGH.Paper.Section14Composite
