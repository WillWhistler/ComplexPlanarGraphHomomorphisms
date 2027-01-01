module

public import SymPlGH.Paper.Section14PlusDiscFamilyChildLift

/-! Geometric data at a C1 row, including the case where the row
is the pairing which retains the descendants of its paired disc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

variable {W A : Type}

/-- A body reached directly or through the left leg of a pairing. -/
def ChildBody (δ : Disc W A) (pair : Bool) (lam : Option (Term W A)) (b : Body W A) : Prop :=
  if pair then ∃ p L Y R a, δ = .pairing (.local p lam b) L Y R a
  else ∃ p, δ = .local p lam b

def childArmPos (pair hasLam : Bool) (q : List Step) : List Step :=
  if pair then Step.compL :: (if hasLam then Step.compR :: q else q)
  else if hasLam then Step.compR :: q else q

theorem ChildBody.valid (K : Kinds W A) {δ : Disc W A} {pair : Bool} {lam : Option (Term W A)} {b : Body W A}
    (hb : ChildBody δ pair lam b) (hv : δ.Valid K) : b.Valid K := by
  cases pair with
  | false =>
    obtain ⟨p, rfl⟩ := hb
    cases lam <;> exact hv.1
  | true =>
    obtain ⟨p,L,Y,R,a,rfl⟩ := hb
    cases lam <;> exact hv.1.1

theorem ChildBody.path (leaf : Disc W A → Bool) {δ : Disc W A} {pair : Bool} {lam : Option (Term W A)}
    {b : Body W A} (hb : ChildBody δ pair lam b) {e : Disc W A × List Step} (he : e ∈ bodyDiscPaths b) :
    let q := childArmPos pair lam.isSome e.2
    q ≠ [] ∧ (e.1, q) ∈ discPrunedFamily leaf δ := by
  cases pair with
  | false =>
    obtain ⟨p, rfl⟩ := hb
    exact childDiscPaths_local leaf he
  | true =>
    obtain ⟨p,L,Y,R,a,rfl⟩ := hb
    exact ⟨by simp [childArmPos], childDiscPaths_pair leaf he L Y R a⟩

variable {n : ℕ} {H : Type} [Group H]

theorem ChildBody.offset (K : Kinds W A) (σ : Fin n → H) (lo : W → Fin n) {δ : Disc W A} {pair : Bool}
    {lam : Option (Term W A)} {b : Body W A} (hb : ChildBody δ pair lam b) (q : List Step) :
    rOffPath K σ lo (δ.term K) (childArmPos pair lam.isSome q) = rOffPath K σ lo (b.term K) q := by
  cases pair with
  | false =>
    obtain ⟨p, rfl⟩ := hb
    exact child_rOffPath_local K σ lo p lam b q
  | true =>
    obtain ⟨p,L,Y,R,a,rfl⟩ := hb
    rw [Disc.term]
    simp only [childArmPos, ↓reduceIte, rOffPath_compL]
    exact child_rOffPath_local K σ lo p lam b q

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (σ : Fin n → H) (lo : Letter → Fin n)
  (S : CouponSignature n)

set_option hygiene false in
local notation "𝐅" b => (decodeArr S (arrBodyItems Cat ws lo b) [[]]).2.2
set_option hygiene false in
local notation "𝐊" => plusKinds Cat ws
set_option hygiene false in
local notation "𝐀" => Section14Composite.Piece P

/-- At any valid root, hitting a parent in the pruned tree fixes both the
occurrence and the offset of every child of that parent. -/
theorem childC1Geometry (leaf : Disc Letter (𝐀) → Bool) {Δ δ : Disc Letter (𝐀)}
    (hv : Δ.Valid 𝐊) {p : List Step} (hm : (δ,p) ∈ discPrunedFamily leaf Δ)
    {pair : Bool} {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)}
    (hb : ChildBody δ pair lam b) (j : Fin (𝐅 b).holes) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let q := childArmPos pair lam.isSome e.2
    let off := rOffPath 𝐊 σ lo (Δ.term 𝐊)
    q ≠ [] ∧ (e.1, p ++ q) ∈ discPrunedFamily leaf Δ ∧
      c1FrontLifts σ (off p) (𝐅 b) j = off (p ++ q) := by
  intro e q off
  have he : (bodyDiscPaths b)[j.val]? = some e := (childArr_get Cat ws lo S b j).1
  obtain ⟨hn, hinner⟩ := ChildBody.path leaf hb (List.mem_of_getElem? he)
  obtain ⟨hs,hv'⟩ := Disc.family_sub 𝐊 Δ hv _ (mem_family_of_mem_discPruned leaf Δ _ hm)
  refine ⟨hn, discPrunedFamily_trans leaf Δ hm hinner, ?_⟩
  change (Δ.term 𝐊).sub p = some (δ.term 𝐊) at hs
  change c1FrontLifts σ (off p) (𝐅 b) j = rOffPath 𝐊 σ lo (Δ.term 𝐊) (p ++ childArmPos pair lam.isSome e.2)
  rw [child_rOffPath_append 𝐊 σ lo p _ hs, ChildBody.offset 𝐊 σ lo hb]
  exact childArr_offset Cat ws σ lo S (off p) b (ChildBody.valid 𝐊 hb hv') j e he


end SymPlGH.Paper.Section14Record
