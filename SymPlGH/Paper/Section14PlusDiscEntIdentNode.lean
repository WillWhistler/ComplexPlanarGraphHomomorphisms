module

public import SymPlGH.Paper.Section14PlusDiscEntIdAppend
public import SymPlGH.Paper.Section14PlusDiscEntCupNode
public import SymPlGH.Paper.Section14PlusDiscBendLegSurf
public import SymPlGH.Paper.Section14PlusDiscRotTgt

/-!
# The typed letters of the images at the identity of a node (Section 14.10, Lemma 14.47)

The identity of a string `X` stands in `D⁺` as one leaf, and in the written-out disc of the root as the identities of the
single letters of `X` (`Cat.idPorts`): in the local tensor of the port at the place of its root entry, or as a leg of
`Λ` in a construction, split by the cups placed later. At its port the letter `j` goes to the identity of the letter `j`,
whose typed letter at the same right lift is the typed letter of the identity of `D⁺` at `j` (`Record.entSim_identPort`).
At its construction the letter `j` goes to the letter of the target of the segment at the place of `j` moved by the
cups placed later (as in the simulation, `BodyInsE.idents`, `IdSurfB.letters`), and the typed letters there follow
`Record.entSim_idPorts_bodyInsAt_append`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Tgt

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws

/-- **The letters of the target of the identities of single letters**: the letter `j` is the letter of the leaf `j`. -/
theorem runTgt_idPorts_leafPorts : ∀ (w : Word), Cat.Listed w → ∀ (o j : ℕ), j < w.length →
    ((runTgt 𝐖 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) o)[j]?).map Prod.fst = some (o + j, 0)
  | [], _, _, j, hj => by simp at hj
  | [a], hw, o, j, hj => by
      have ha := Cat.word_leafAddr ws a (hw a (List.mem_singleton_self a))
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, runTgt, lettersAt, portWordAt, ha]
  | a :: b :: w, hw, o, j, hj => by
      have ha := Cat.word_leafAddr ws a (hw a (List.mem_cons_self))
      have hrest : Cat.Listed (b :: w) := fun y hy => hw y (List.mem_cons_of_mem _ hy)
      have hl : (runTgt 𝐖 (.identity (Cat.leafAddr ws a, false) : CExpr P.R.signature) o).length = 1 := by
        simp [runTgt, lettersAt, portWordAt, ha]
      change ((runTgt 𝐖 (.identity (Cat.leafAddr ws a, false)) o ++
        runTgt 𝐖 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (b :: w))) (o + 1))[j]?).map Prod.fst = _
      rcases j with _ | j
      · simp [runTgt, lettersAt, portWordAt, ha]
      · rw [List.getElem?_append_right (by rw [hl]; omega), hl]
        have := runTgt_idPorts_leafPorts (b :: w) hrest (o + 1) j (by simp at hj ⊢; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- **The target of a construction is read at the front of the construction followed by any rest.** -/
theorem runTgt_body_append_prefix : ∀ (B B' : Body Letter (Section14Composite.Piece P)) (o k : ℕ),
    k < (runTgt 𝐖 (flatten Cat ws (B.term 𝐊)) o).length →
    (runTgt 𝐖 (flatten Cat ws ((B.append B').term 𝐊)) o)[k]? = (runTgt 𝐖 (flatten Cat ws (B.term 𝐊)) o)[k]?
  | .nil, _, o, k, hk => by
      have : runTgt 𝐖 (flatten Cat ws (Body.term 𝐊 (.nil : Body Letter (Section14Composite.Piece P)))) o = [] :=
        runTgt_idPorts_nil Cat ws o
      rw [this] at hk; simp at hk
  | .disc d r, B', o, k, hk => by
      simp only [Body.append, Body.term, flatten, runTgt, List.length_append] at hk ⊢
      by_cases h : k < (runTgt 𝐖 (flatten Cat ws (d.term 𝐊)) o).length
      · rw [List.getElem?_append_left h, List.getElem?_append_left h]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        exact runTgt_body_append_prefix r B' _ _ (by omega)
  | .leg w r, B', o, k, hk => by
      simp only [Body.append, Body.term, flatten, runTgt, List.length_append] at hk ⊢
      by_cases h : k < (runTgt 𝐖 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) o).length
      · rw [List.getElem?_append_left h, List.getElem?_append_left h]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        exact runTgt_body_append_prefix r B' _ _ (by omega)

end Tgt

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {dimE : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr

/-- **The identity of a string in `D⁺` and the identities of its letters in the disc of the root at the same right
lift**, the letter map taking the letter `j` to the identity of the letter `j`. -/
theorem Record.entSim_identPort {p0 : ℕ × Bool} {X : Word} (hX : Cat.Listed X) (hw : portWordAt (𝐖) p0 = X)
    {o oD iD vbD : ℕ} {l : H}
    (hD : PosAtL 𝐎 1 (𝐜𝐃) (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program X)) oD iD vbD l)
    (hmap : ∀ j, U (o, j) → j < X.length → 𝐌 (o, j) = (oD + j, 0)) :
    𝐄𝐒 (Cat.idPorts r.program [p0]) o l := by
  refine Record.entSim_idPorts_of_entry fun x j h1 h2 hx a ha => ?_
  simp only [portLens, List.map_cons, List.map_nil, identsLetter, List.length_cons, List.length_nil,
    List.sum_nil, Nat.zero_add] at h2
  split_ifs at h2 with hc
  · cases h2
    obtain ⟨h0, hjl⟩ := hc
    have h0' : x.1 - o = 0 := by omega
    rw [h0'] at hjl
    simp only [List.getD_cons_zero] at hjl
    rw [hw] at hjl
    have hx' : x = (o, x.2) := Prod.ext (by omega) rfl
    rw [hx'] at hx ⊢
    rw [hmap x.2 hx hjl]
    have ho : outLettersC P.X (𝐖) (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program X)) =
        X.map P.X.letterOf := by
      rw [(rot_idPorts_letters Cat r.program _).2, pws_leafPorts _ hX]
    refine posAtL_typed_target hD ho (runTgt_idPorts_leafPorts X hX oD x.2 hjl) ?_
    simpa [PlusCatalogue.pws, hw, h0'] using ha

/-- **The step of an identity node standing in `D⁺`, at the disc of the root**, its port a word of the program: no disc,
its construction a leg of `Λ` split by the cups placed later, the identity of its string in its port. -/
theorem Record.entInv_ident_at {i o p : ℕ}
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊)) (hpiece : PieceHyps Cat r.program dimE)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hW : Cat.WordsListed r.program)
    (he : r.exprs[i]? = some (.ident p)) (hw : WrapNodeAt Cat K r i o) (hp : p < r.program.length) :
    Record.EntInv Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr i o := by
  have hx := Record.xAt_ident hw he
  have hwd := portWordAt_flatAddr_false Cat r.program hp
  have hX : Cat.Listed (Cat.flatW (r.program.word p)) := by
    have := PlusCatalogue.portWordAt_listed hW (Cat.flatAddr r.program p, false)
    rw [hwd] at this; exact this
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ hl
    obtain ⟨Δ, hΔ, -⟩ := hl
    rw [Record.partsAt'_ident he] at hΔ
    cases hΔ
  · intro iT vbT lT hT Pth Bimg Bpost σ E' hl iD vbD lD hD hlt
    have hsub := Record.dLinkBody_sub hl
    obtain ⟨hvA, hdA⟩ := Record.dLinkBody_valid hvR hdR hl
    obtain ⟨b, hb, -, hins, hroot⟩ := hl
    rw [Record.partsAt'_ident he] at hb
    cases hb
    have hinsAt := hins.toAt
    have hm : ∀ (x : ℕ × ℕ) j, o ≤ x.1 →
        identsLetter (portLens (𝐖) [(Cat.flatAddr r.program p, false)]) (x.1 - o) x.2 = some j → U x →
        ((runTgt (𝐖) (flatten Cat r.program ((Bimg.append Bpost).term 𝐊)) (compressedBase (𝐜𝐃) Pth 0))[σ j]?).map
          Prod.fst = some (𝐌 x) := by
      intro x j h1 h2 _
      simp only [portLens, List.map_cons, List.map_nil, identsLetter, List.length_cons, List.length_nil] at h2
      split_ifs at h2 with hc
      cases h2
      obtain ⟨h0, hjl⟩ := hc
      have h0' : x.1 - o = 0 := by omega
      rw [h0'] at hjl
      simp only [List.getD_cons_zero, hwd] at hjl
      have hx' : x = (o, x.2) := Prod.ext (by omega) rfl
      rw [hx']
      obtain ⟨p', q', lo', hi', hm, hwin, hs⟩ := BodyInsE.idents (g := x.2) hins
        (p := []) (w := []) (q := [Step.tens_l]) (o := o) (ls := [(Cat.flatW (r.program.word p)).length]) (lo := 0)
        (hi := none) (by rw [Record.letterEs'_ident he]; simp [partL]) (by simp [winOK])
        (by simpa using (IdSurfB.leg (K := 𝐊) (w := Cat.flatW (r.program.word p)) Body.nil hjl))
      obtain ⟨⟨pos, w0, q0, oT', kk⟩, he0, hpe, -, hk0⟩ := hroot _ hm
      simp only [Prod.mk.injEq] at hpe hk0
      obtain ⟨rfl, rfl⟩ := hk0
      obtain ⟨h1, -⟩ := IdSurfB.letters hs Bpost (compressedBase (𝐜𝐃) Pth 0) hvA hdA
      have hbase : compressedBase (𝐜𝐃) (pos ++ q0) 0 =
          compressedBase (flatten Cat r.program ((Bimg.append Bpost).term 𝐊)) (p' ++ q')
            (compressedBase (𝐜𝐃) Pth 0) := by
        rw [hpe]; exact compressedBase_append_of _ _ _ _ _ hsub
      have hlt' : σ x.2 < (runTgt (𝐖) (flatten Cat r.program (Bimg.term 𝐊)) (compressedBase (𝐜𝐃) Pth 0)).length :=
        (List.getElem?_eq_some_iff.mp h1).1
      simp only [Nat.sub_self, List.take_zero, List.sum_nil, Nat.zero_add]
      rw [runTgt_body_append_prefix Bimg Bpost _ _ hlt', h1]
      simp only [Option.map_some]
      congr 1
      refine (letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext _ hap he0 ?_).symm
      have hlo : lo' ≤ x.2 := by simp [winOK] at hwin; exact hwin.1
      simp [letterAtEntry, identsLetter, hjl, hwin, hbase]
    have hwf : Cat.pws r.program [(Cat.flatAddr r.program p, false)] =
        (Body.leg (Cat.flatW (r.program.word p)) (.nil : Body Letter (Section14Composite.Piece P))).front 𝐊 := by
      simp [PlusCatalogue.pws, hwd, Body.front]
    rw [hlt, hx]
    exact Record.entSim_idPorts_bodyInsAt_append hσ hinsAt hpiece hvA hdA hD hwf hm
  · intro iT vbT lT hT Pth t hl iD vbD lD hD hlt
    obtain ⟨ht, -, hroot⟩ := hl
    rw [Record.partsAt'_ident he] at ht
    simp only [Option.some.injEq] at ht
    subst ht
    rw [Record.letterEs'_ident he] at hroot
    obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot _ (List.mem_singleton_self _)
    have hbase : compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 = compressedBase (𝐜𝐃) Pth 0 := by
      rw [hp0]; simp [partL]
    rw [← hbase] at hD
    rw [hlt, hx]
    refine Record.entSim_identPort hX hwd hD fun j _ hj => ?_
    obtain ⟨p0', w0, q0, o0, k0⟩ := e0
    simp only [partL, Prod.mk.injEq] at hk0
    obtain ⟨h1, h2⟩ := hk0
    subst o0 k0
    have := letterMapD'_idents_apart (extMap := extMap) (cD := 𝐜𝐃) (x := (o, j)) (g := j) hext hap he0 rfl
      (le_refl o) (by simp [identsLetter]; omega)
    simpa using this

end SymPlGH.Paper.Section14Record
