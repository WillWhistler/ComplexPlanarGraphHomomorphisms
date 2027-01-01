module

public import SymPlGH.Paper.Section14PlusDiscRotSidesAt
public import SymPlGH.Paper.Section14PlusDiscFamilyPairInner

/-!
# The sources of the sides at the actual part of the disc (Section 14.10, Lemma 14.47)

Cups placed strictly inside the front of the disc of the map of a rotated form never reach the two initial inclusions:
a cup at a place `n` with `0 < n` and `n` short of the end of the front goes into the body of a local tensor with its
map, so the inclusions stay the outermost local tensors of the part before the final pairing
(`insertCup_inclRL`, `DiscInnerE.inclRL`). So the sources of the actual disc reach the reader variables of the
inclusions at the same leaves as in the original disc (`rotIncl_actual`), and the source clause of the half of the sides
and the seams holds at the actual disc with the images of the sources of the sides read at the original disc
(`rotSides_src_actual`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws

/-! ## The inclusions stay outermost -/

variable (oR oL : Option (RotSide P))

theorem front_inclR (Δ : Disc Letter (Piece P)) : (inclR oR oL Δ).front 𝐊 = Δ.front 𝐊 := by
  cases oR <;> simp [inclR, Disc.front, Body.front]

theorem front_inclL (Δ : Disc Letter (Piece P)) : (inclL Cat oR oL Δ).front 𝐊 = Δ.front 𝐊 := by
  cases oL <;> simp [inclL, Disc.front, Body.front]

theorem insertCup_inclR (Δ : Disc Letter (Piece P)) {n : ℕ} (X : List Letter) (h0 : n ≠ 0)
    (hn : n < (Δ.front 𝐊).length) :
    (inclR oR oL Δ).insertCup 𝐊 n X = inclR oR oL (Δ.insertCup 𝐊 n X) := by
  cases oR with
  | none => rfl
  | some sp =>
      have h1 : ¬ ((Disc.local (sp.incl.src ++ sideSrc oL) (some (.tensor (.atom sp.incl) (.ident (sideSrc oL))))
          (.disc Δ .nil)).front 𝐊).length ≤ n := by
        simp only [Disc.front, Body.front, List.append_nil]; omega
      simp only [inclR, Disc.insertCup, h0, h1, if_false, Body.insertCup, Nat.le_of_lt hn, if_true]

theorem insertCup_inclL (Δ : Disc Letter (Piece P)) {n : ℕ} (X : List Letter) (h0 : n ≠ 0)
    (hn : n < (Δ.front 𝐊).length) :
    (inclL Cat oR oL Δ).insertCup 𝐊 n X = inclL Cat oR oL (Δ.insertCup 𝐊 n X) := by
  cases oL with
  | none => rfl
  | some sp =>
      have h1 : ¬ ((Disc.local (rotSideColours Cat oR ++ sp.incl.src)
          (some (.tensor (.ident (rotSideColours Cat oR)) (.atom sp.incl))) (.disc Δ .nil)).front 𝐊).length ≤ n := by
        simp only [Disc.front, Body.front, List.append_nil]; omega
      simp only [inclL, Disc.insertCup, h0, h1, if_false, Body.insertCup, Nat.le_of_lt hn, if_true]

/-- **A cup placed strictly inside the front of the two inclusions goes past them.** -/
theorem insertCup_inclRL (Δ : Disc Letter (Piece P)) {n : ℕ} (X : List Letter) (h0 : n ≠ 0)
    (hn : n < ((inclR oR oL (inclL Cat oR oL Δ)).front 𝐊).length) :
    (inclR oR oL (inclL Cat oR oL Δ)).insertCup 𝐊 n X = inclR oR oL (inclL Cat oR oL (Δ.insertCup 𝐊 n X)) := by
  rw [front_inclR, front_inclL] at hn
  rw [insertCup_inclR Cat ws oR oL _ X h0 (by rw [front_inclL]; exact hn), insertCup_inclL Cat ws oR oL _ X h0 hn]

variable {Cat ws oR oL}

/-- **Along insertions strictly inside the front, the two inclusions stay outermost.** -/
theorem DiscInnerE.inclRL {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)}
    {cutAt : ℕ → ℕ → π → Option (π × π)} {Δ : Disc Letter (Piece P)}
    {E : List (List Step × List Letter × (List Step × ℕ × π))} :
    ∀ {F : Disc Letter (Piece P)} {E' : List (List Step × List Letter × (List Step × ℕ × π))} {σ : ℕ → ℕ},
      DiscInnerE 𝐊 isDisc splitAt cutAt (inclR oR oL (inclL Cat oR oL Δ)) E F E' σ →
      ∃ Δ', F = inclR oR oL (inclL Cat oR oL Δ')
  | _, _, _, .refl _ _ => ⟨Δ, rfl⟩
  | _, _, _, .cup n X _ h _ h0 hn _ => by
      obtain ⟨Δ', rfl⟩ := DiscInnerE.inclRL h
      exact ⟨Δ'.insertCup 𝐊 n X, insertCup_inclRL Cat ws oR oL Δ' X h0 hn⟩

/-- **The part before the final pairing of the actual disc of a map of a rotated form** keeps the two inclusions
outermost, when the actual disc comes from the original one by insertions strictly inside its front. -/
theorem rotDisc'_actual_inclRL {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)}
    {cutAt : ℕ → ℕ → π → Option (π × π)} {ss : List (Option (RotSide P) × Option (RotSide P))} {c₁ c₂ : List Item}
    {dJ Gf : Disc Letter (Piece P)} {R' : Word} {E₀ E : List (List Step × List Letter × (List Step × ℕ × π))}
    {σ : ℕ → ℕ}
    (h : DiscInnerE 𝐊 isDisc splitAt cutAt (rotDisc' Cat ws oR oL ss c₁ c₂ dJ) E₀
      (.pairing Gf [] (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) R'
        ⟨.pairing, Cat.capPorts ws (leafPorts Cat ws (Cat.pws ws (Cat.ports ws c₁))),
          WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) ++ Cat.pws ws (Cat.ports ws c₁), []⟩) E σ)
    (hv : (rotDisc' Cat ws oR oL ss c₁ c₂ dJ).Valid 𝐊) :
    ∃ Δ', Gf = inclR oR oL (inclL Cat oR oL Δ') := by
  obtain ⟨D, R'', Ea', heq, hD, -⟩ := DiscInnerE.pair (Ea := []) hv (by simp) h
  cases heq
  exact DiscInnerE.inclRL hD.toInner

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {c : CExpr P.R.signature} {y : List (Fin d)}
  {l : H} {o i vb : ℕ} {r s : RotSide P}
  {Δ : Disc Letter (Section14Composite.Piece P)} {Y R : Word} {pp : Section14Composite.Piece P}

set_option quotPrecheck false
set_option hygiene false
local notation "𝑊" => Cat.plusProgram ws
local notation "𝐈" => RotInclSrc T code act inProgram outP X (𝑊) passes c y
local notation "𝐂" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (rotSideColours Cat (some r)))
/-- The flattened disc with the two inclusions outermost in its part before the pairing. -/
local notation "𝐃" rt:arg lt:arg => flatten Cat ws (Disc.term (plusKinds Cat ws)
  (Disc.pairing (inclR rt lt (inclL Cat rt lt Δ)) [] Y R pp))

/-- The first input reaches the right inclusion when present. -/
theorem rotInclR_onG {left : Option (RotSide P)} (hact : ∀ t, act t 1 = 1)
    (hp : PosAtL outP 1 c (𝐃 (some r) left) o i vb l) (hr : RotInclForm Cat ws r) :
    𝐈 l (𝐃 (some r) left) o vb 0 (o,1) := by
  simp only [inclR, Disc.term, Body.term, flatten] at hp ⊢
  apply RotInclSrc.comp
  apply RotInclSrc.comp
  apply RotInclSrc.tensor_left _ hact (occFree_idPorts Cat ws _)
  exact hr.reader hact hp.compL.compL.tens_l

/-- The lone left inclusion follows one empty identity leaf. -/
theorem rotInclL_onG (hact : ∀ t, act t 1 = 1)
    (hp : PosAtL outP 1 c (𝐃 none (some s)) o i vb l) (hs : RotInclForm Cat ws s) :
    𝐈 l (𝐃 none (some s)) o vb 0 (o+1,1) := by
  simp only [inclR, inclL, Disc.term, Body.term, flatten] at hp ⊢
  have hi : inLen (𝑊) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (rotSideColours Cat none))) = 0 := by
    simp [rotSideColours, Section14Composite.leafPorts, PlusCatalogue.idPorts, inLen, portWordAt,
      Cat.word_emptyAddr ws]
  apply RotInclSrc.comp
  apply RotInclSrc.comp
  have hh := (hs.reader (T := T) (code := code) (X := X) (inProgram := inProgram)
    (passes := passes) (y := y) hact hp.compL.compL.tens_r).tensor_right _
  rw [hi] at hh
  exact hh

/-- With both inclusions present the left input is relayed by the identity alongside the right inclusion, to the
reader at the leaf `9`. -/
theorem rotInclRL_onG (hact : ∀ t, act t 1 = 1)
    (hp : PosAtL outP 1 c (𝐃 (some r) (some s)) o i vb l)
    (hr : RotInclForm Cat ws r) (hs : RotInclForm Cat ws s) (hlisted : Cat.Listed s.incl.src) :
    𝐈 l (𝐃 (some r) (some s)) o vb 1 (o+9,1) := by
  let ids := Cat.idPorts ws (Section14Composite.leafPorts Cat ws s.incl.src)
  have hs₁ : leafCount ids = 1 ∧ 0 < inLen (𝑊) ids := by
    obtain ⟨a,k,hes,-⟩ := hs
    have ha := hlisted a (by simp [hes])
    simp [ids, hes, Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount, inLen,
      portWordAt, Cat.word_leafAddr ws a ha]
  have hcol : leafCount (𝐂) = 2 := rfl
  have he : o + leafCount (.tensor r.incl.expr ids) + leafCount (𝐂) = o+9 := by
    rw [leafCount, hr.leaves, hs₁.1, hcol]
  simp only [inclR, inclL, sideSrc, Disc.term, Body.term, flatten] at hp ⊢
  apply RotInclSrc.comp
  have hw := PosAtL.wireBands (T := T) (code := code) (act := act) (inProgram := inProgram)
    (X := X) (ws := 𝑊) (passes := passes) (y := y) hp.compL
  have hi := hs.reader (T := T) (code := code) (X := X) (inProgram := inProgram)
    (passes := passes) (y := y) hact hp.compL.compR.tens_l.compL.tens_r
  have hi' := hi.tensor_right (𝐂)
  dsimp [ids] at he
  rw [← hr.out_len o, he] at hi'
  have h := RotInclSrc.through_id (j := 0) (a := (o+9,1)) (hw := hw)
    (hact := hact) (hr := IsIdTree.idPorts Cat ws _) (hj := hs₁.2)
  rw [hr.in_len] at h
  apply h
  apply RotInclSrc.tensor_left _ hact (occFree_idPorts Cat ws _)
  exact hi'.comp _

variable {right left : Option (RotSide P)}

/-- **Each initial place of a disc with the two inclusions outermost reaches the reader of its inclusion.** -/
theorem rotIncl_onG (hact : ∀ t, act t 1 = 1)
    (hp : PosAtL outP 1 c (𝐃 right left) o i vb l)
    (hr : ∀ r ∈ right, RotInclForm Cat ws r) (hs : ∀ s ∈ left, RotInclForm Cat ws s)
    (hlisted : Cat.Listed (sideSrc left)) {j : ℕ}
    (hj : j < (sideSrc right ++ sideSrc left).length) :
    𝐈 l (𝐃 right left) o vb j (rotInclLetter o right j) := by
  have hlen {u : Option (RotSide P)} (hu : ∀ r ∈ u, RotInclForm Cat ws r) :
      (sideSrc u).length = u.toList.length := by
    cases u with
    | none => rfl
    | some r =>
      obtain ⟨a, -, he, -⟩ := hu r rfl
      rw [sideSrc, he]; rfl
  rw [List.length_append, hlen hr, hlen hs] at hj
  cases right with
  | none =>
    cases left with
    | none => exact False.elim (Nat.not_lt_zero _ hj)
    | some s =>
      have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
      subst j
      exact rotInclL_onG hact hp (hs s rfl)
  | some r =>
    cases j with
    | zero => exact rotInclR_onG hact hp (hr r rfl)
    | succ j =>
      cases left with
      | none => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj))
      | some s =>
        have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hj))
        subst j
        exact rotInclRL_onG hact hp (hr r rfl) (hs s rfl) hlisted

variable {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}
  {ss : List (Option (RotSide P) × Option (RotSide P))} {c₁ c₂ : List Item} {dJ Gf : Disc Letter (Section14Composite.Piece P)}
  {R' : Word} {E₀ E : List (List Step × List Letter × (List Step × ℕ × π))} {σ : ℕ → ℕ}

/-- The final pairing of the disc of a map of a rotated form with the actual right string `R'`. -/
local notation "𝐏𝐚" G:arg => flatten Cat ws (Disc.term (plusKinds Cat ws)
  (Disc.pairing G [] (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) R'
    ⟨.pairing, Cat.capPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws (Cat.ports ws c₁))),
      WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) ++ Cat.pws ws (Cat.ports ws c₁), []⟩))

/-- **Each initial place of the actual disc of a map of a rotated form reaches the reader of its inclusion**, at the
leaves of the original disc, when the actual disc comes from the original one by insertions strictly inside its
front. -/
theorem rotIncl_actual (hact : ∀ t, act t 1 = 1)
    (h : DiscInnerE (plusKinds Cat ws) isDisc splitAt cutAt (rotDisc' Cat ws right left ss c₁ c₂ dJ) E₀
      (.pairing Gf [] (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) R'
        ⟨.pairing, Cat.capPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws (Cat.ports ws c₁))),
          WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) ++ Cat.pws ws (Cat.ports ws c₁), []⟩) E σ)
    (hv : (rotDisc' Cat ws right left ss c₁ c₂ dJ).Valid (plusKinds Cat ws))
    (hp : PosAtL outP 1 c (𝐏𝐚 Gf) o i vb l)
    (hr : ∀ r ∈ right, RotInclForm Cat ws r) (hs : ∀ s ∈ left, RotInclForm Cat ws s)
    (hlisted : Cat.Listed (sideSrc left)) {j : ℕ}
    (hj : j < (sideSrc right ++ sideSrc left).length) :
    𝐈 l (𝐏𝐚 Gf) o vb j (rotInclLetter o right j) := by
  obtain ⟨Δ', rfl⟩ := rotDisc'_actual_inclRL h hv
  exact rotIncl_onG hact hp hr hs hlisted hj

/-- **The source clause of the half of the sides and the seams at the actual disc**: the images of the sources of the
sides read at the original disc `rotDisc'` standing at the leaf `o` are reached with move `1` from the initial places of
the actual disc. -/
theorem rotSides_src_actual (hact : ∀ t, act t 1 = 1)
    (h : DiscInnerE (plusKinds Cat ws) isDisc splitAt cutAt (rotDisc' Cat ws right left ss c₁ c₂ dJ) E₀
      (.pairing Gf [] (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) R'
        ⟨.pairing, Cat.capPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws (Cat.ports ws c₁))),
          WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) ++ Cat.pws ws (Cat.ports ws c₁), []⟩) E σ)
    (hv : (rotDisc' Cat ws right left ss c₁ c₂ dJ).Valid (plusKinds Cat ws))
    (hp : PosAtL outP 1 c (𝐏𝐚 Gf) o i vb l)
    (hr : ∀ r ∈ right, RotInclForm Cat ws r) (hs : ∀ s ∈ left, RotInclForm Cat ws s)
    (hlisted : Cat.Listed (sideSrc left)) (n : ℕ) :
    ∀ (j : ℕ) (e : ℕ × ℕ),
      (srcWO (fun m => readTarget (flatten Cat ws (Disc.term (plusKinds Cat ws) (rotDisc' Cat ws right left ss c₁ c₂ dJ)))
          o (rotSideSIR right left ss n m)) (sideCurs right) ++
        srcWO (fun m => readTarget (flatten Cat ws (Disc.term (plusKinds Cat ws) (rotDisc' Cat ws right left ss c₁ c₂ dJ)))
          o (rotSideSIL right left ss n m)) (sideCurs left))[j]? = some e →
      𝐈 l (𝐏𝐚 Gf) o vb j e := by
  intro j e he
  obtain ⟨rfl, hj⟩ := rotSides_src_letters Cat ws right left ss c₁ c₂ dJ hr hs n o j e he
  exact rotIncl_actual hact h hv hp hr hs hlisted hj

end SymPlGH.Paper.Section14Record
