module

public import SymPlGH.Paper.Section14PlusDiscNodeStepAt
public import SymPlGH.Paper.Section14PlusDiscNodeTyping
public import SymPlGH.Paper.Section14PlusDiscBendLegSurf
public import SymPlGH.Paper.Section14PlusDiscLetterMapLeafSim
public import SymPlGH.Paper.Section14PlusDiscCupChain

/-!
# The step of an identity of `D⁺` (Section 14.10, Lemma 14.47)

The node `.ident p` has the identity of the port of `p` as its expansion; its parts are no disc, the construction (C1)
of the string `X` of `p` as one leg, and the identity of `X` as the local tensor in its port. Its letter entries are the
identities of the letters of `X`, at the construction and at the port.

* `Record.xAt_ident`, `Record.partsAt'_ident`, `Record.letterEs'_ident`: the expansion, the parts and the entries;
* `IdSurfB.letters`: the letters of an identity of legs of a construction, at the leaf of the identity;
* `NodeSimS.identOcc`: an identity against a part without occurrences, by the letters at its two boundaries;
* `Record.nodeInvPort_ident`: the identity of the port against the identities of its letters (`NodeSim.ident_letterMapD'`);
* `Record.nodeInvBody_ident`: the identity of the port against its legs with the cups placed later;
* `Record.seatStep_ident`: the step of the node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record

section Append

variable {W A : Type} {K : Kinds W A}

/-- The conditions of the discs of an appended construction hold for its second part. -/
theorem Body.valid_append_right_leaf : ∀ (a b : Body W A), (a.append b).Valid K → b.Valid K
  | .nil, _, h => h
  | .disc _ r, b, h => Body.valid_append_right_leaf r b h.2
  | .leg _ r, b, h => Body.valid_append_right_leaf r b h

end Append

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" t:arg => flatten Cat ws t

/-- The parts of an appended construction denote their values on its second part. -/
theorem partsDen_append_right : ∀ (a b : Body Letter (Piece P)), PartsDen Cat ws ((a.append b).term 𝐊) →
    PartsDen Cat ws (b.term 𝐊)
  | .nil, _, h => h
  | .disc _ r, b, h => partsDen_append_right r b (partsDen_tensor_iff.mp h).2
  | .leg _ r, b, h => partsDen_append_right r b (partsDen_tensor_iff.mp h).2

/-- **The letters of an identity of legs of a construction (C1)**: the letter `j` of the identity at the path `Pp` is
the letter `k` of the target and the letter `kS` of the source of the written-out construction, one letter per leaf,
at the leaf of the identity (read in the construction followed by any construction `B'`). -/
theorem IdSurfB.letters {B : Body Letter (Piece P)} {Pp : List Step} {j k kS : ℕ} (h : IdSurfB 𝐊 B Pp j k kS) :
    ∀ (B' : Body Letter (Piece P)) (o : ℕ), (B.append B').Valid 𝐊 → PartsDen Cat ws ((B.append B').term 𝐊) →
      (runTgt 𝐖 (𝐅 (B.term 𝐊)) o)[k]? =
          some ((compressedBase (𝐅 ((B.append B').term 𝐊)) Pp o + j, 0), false) ∧
        (runSrc 𝐖 (𝐅 (B.term 𝐊)) o)[kS]? =
          some ((compressedBase (𝐅 ((B.append B').term 𝐊)) Pp o + j, 0), false) := by
  induction h with
  | @leg w r j hj =>
    intro B' o _ hd
    have hL : Cat.Listed w := partsDen_ident_iff.mp (partsDen_tensor_iff.mp hd).1
    have hlen := bandIds_tgt Cat ws w hL o
    have hj' : j < (Section14Composite.leafPorts Cat ws w).length := by simpa [Section14Composite.leafPorts] using hj
    have h1 := wireIdent_src Cat ws _ (bandIds_single Cat ws w hL) o j hj'
    have hlt : j < (runTgt 𝐖 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) o).length := by omega
    have hlt' : j < (runSrc 𝐖 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) o).length := by
      rw [rotPos_ends]; exact hlt
    simp only [Body.append, Body.term, flatten, runTgt, runSrc, compressedBase, compressedBase_nil]
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_append_left hlt, ← rotPos_ends, h1]
    · rw [List.getElem?_append_left hlt', h1]
  | @legR w r Pp j k kS _ ih =>
    intro B' o hv hd
    have hd' := partsDen_tensor_iff.mp hd
    have hL : Cat.Listed w := partsDen_ident_iff.mp hd'.1
    have hlen := bandIds_tgt Cat ws w hL o
    have hlenS : (runSrc 𝐖 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) o).length = w.length := by
      rw [rotPos_ends]; exact hlen
    obtain ⟨i1, i2⟩ := ih B' _ hv hd'.2
    simp only [Body.append, Body.term, flatten, runTgt, runSrc, compressedBase]
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]; exact i1
    · rw [List.getElem?_append_right (by omega), hlenS, Nat.add_sub_cancel_left]; exact i2
  | @discR d r Pp j k kS _ ih =>
    intro B' o hv hd
    have hd' := partsDen_tensor_iff.mp hd
    have hvd : d.Valid 𝐊 := hv.1
    have hlen := PartsDen.front_length hd'.1 hvd o
    have hlenS : (runSrc 𝐖 (𝐅 (d.term 𝐊)) o).length = d.port.length := by
      rw [partsDen_runSrc_length hd'.1, (Disc.term_typed 𝐊 d hvd).2.1]
    obtain ⟨i1, i2⟩ := ih B' _ hv.2 hd'.2
    simp only [Body.append, Body.term, flatten, runTgt, runSrc, compressedBase]
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]; exact i1
    · rw [List.getElem?_append_right (by omega), hlenS, Nat.add_sub_cancel_left]; exact i2

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐗" p => Cat.flatW (r.program.word p)

/-- **The expansion of an identity** is the identity of the port of its string. -/
theorem Record.xAt_ident {i o p : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.ident p)) :
    Record.xAt Cat K r i = .identity (Cat.flatAddr r.program p, false) := by
  obtain ⟨c0, hc, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc'
  simp [Record.xAt, hc, ← hc']

/-- **The parts of an identity**: no disc, one leg, the identity of its string. -/
theorem Record.partsAt'_ident {i p : ℕ} (he : r.exprs[i]? = some (.ident p)) :
    Record.partsAt' Cat leg cands K r i = ⟨none, some (.leg (𝐗 p) .nil), some (.ident (𝐗 p))⟩ := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq_env Cat leg cands K r i hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  rfl

/-- **The letter entries of an identity**: the identities of the letters of its string at its construction and at its
port. -/
theorem Record.letterEs'_ident {i o p : ℕ} (he : r.exprs[i]? = some (.ident p)) :
    Record.letterEs' Cat K r leg cands ext i o =
      ([], [partL [Step.tens_l] o (.idents [(𝐗 p).length] 0 none)], [partL [] o (.idents [(𝐗 p).length] 0 none)]) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he']

/-- **An identity has no disc.** -/
theorem Record.nodeInvDisc_ident {i o p : ℕ} (he : r.exprs[i]? = some (.ident p))
    {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature} :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i o := by
  intro _ _ _ _ _ _ _ _ hl
  obtain ⟨Δ, hΔ, -⟩ := hl
  rw [Record.partsAt'_ident he] at hΔ
  cases hΔ

/-- **The step of an identity at the local tensor in its port**: the identity of the port of its string against the
identities of the letters of the string, through the root entry of the identities. -/
theorem Record.nodeInvPort_ident {i o p : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.ident p))
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1)
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) :
    Record.NodeInvPort Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth t hl iD vbD lD hD hlT
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hx := Record.xAt_ident hw he
  obtain ⟨c0, hc0, -⟩ := hw
  have hlet := Record.nodeLetters_dLinkPort (ext := ext) (Δr := Δr) (T := T) HD hnc hrot hS hi hc0 hl
  obtain ⟨ht, -, hent⟩ := hl
  rw [Record.partsAt'_ident he] at ht
  cases ht
  have hL : Cat.Listed (𝐗 p) := partsDen_ident_iff.mp
    ((Record.partsAt'_letters HD hnc hrot hS hi).2.2 _ (by rw [Record.partsAt'_ident he])).2.1
  obtain ⟨⟨pos, w, q, oT', kk⟩, he0, hpe, -, hk0⟩ :=
    hent (partL [] o (.idents [(𝐗 p).length] 0 none)) (by rw [Record.letterEs'_ident he]; simp)
  simp only [partL, List.append_nil, Prod.mk.injEq] at hpe hk0
  obtain ⟨hoo, rfl⟩ := hk0
  rw [hoo] at he0
  rw [hx] at hT hlet ⊢
  have hlen : (Section14Composite.leafPorts Cat r.program (𝐗 p)).length =
      (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length := by
    have h1 := (hlet.2.2 o (compressedBase (𝐜𝐃) Pth 0))
    simp only [flatten] at h1
    rw [bandIds_tgt Cat r.program _ hL] at h1
    simp only [runTgt, lettersAt, List.length_map, List.length_range] at h1
    simp [Section14Composite.leafPorts, h1]
  exact ⟨NodeSim.ident_letterMapD' hext hap he0 (by rw [hpe]) (by simp [Section14Composite.leafPorts]) hact
    hT.posAt hlen (bandIds_single Cat r.program _ hL), hlet.1, hlet.2.1⟩


/-- **The construction of a node at a place as a segment, followed by the rest**: valid, with parts denoting their
values. -/
theorem Record.dLinkBody_valid {i o : ℕ} {Pth : List Step} {Bimg Bpost : Body Letter (Section14Composite.Piece P)}
    {σ : ℕ → ℕ} {E' : List LetterEntry} (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (h : Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E') :
    (Bimg.append Bpost).Valid 𝐊 ∧ PartsDen Cat r.program ((Bimg.append Bpost).term 𝐊) := by
  obtain ⟨-, -, ⟨Pd, q, lam, Bpre, hfam, -⟩, -, -⟩ := h
  have hv := FamDiscAt.valid hfam hvR
  have hd := FamDiscAt.partsDen hfam hdR
  cases lam with
  | none =>
      exact ⟨Body.valid_append_right_leaf Bpre _ hv.1, partsDen_append_right Bpre _ (by simpa [Disc.term] using hd)⟩
  | some l =>
      exact ⟨Body.valid_append_right_leaf Bpre _ hv.1,
        partsDen_append_right Bpre _ (partsDen_comp_iff.mp (by simpa [Disc.term] using hd)).2⟩

/-- The parts of a construction of legs with cups placed in it are cups. -/
theorem BodyInsAt.parts_cups {b B : Body Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ}
    (h : BodyInsAt 𝐊 b B σ) (hb : ∀ a ∈ (b.term 𝐊).parts, ∃ Y, a = (𝐊).cup Y) :
    ∀ a ∈ (B.term 𝐊).parts, ∃ Y, a = (𝐊).cup Y := by
  induction h with
  | refl => exact hb
  | cup n X _ _ _ _ ih =>
      intro a ha
      rcases (parts_body_insertCup_iff (𝐊) _ n X a).mp ha with h | h
      · exact ih a h
      · exact ⟨X, h⟩

section Sim

variable {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {cT cD tD : CExpr P.R.signature} {σ : ℕ → ℕ} {q : ℕ × Bool}
  {oT oD iT vbT vbD : ℕ} {lT lD : H}

/-- **An identity of `D⁺` against a part without occurrences**, up to the places `σ` of the target: only the letters at
the two boundaries are to be matched, each at the image of the letter of the identity. -/
theorem NodeSimS.identOcc (hact : ∀ t, act t 1 = 1) (ht : PosAt cT (.identity q) oT iT vbT)
    (hfree : OccFree tD = true)
    (hsrc : ∀ j < (portWordAt (𝐖) q).length, U (oT, j) → ((runSrc (𝐖) tD oD)[j]?).map Prod.fst = some (lm (oT, j)))
    (htgt : ∀ j < (portWordAt (𝐖) q).length, U (oT, j) →
      ((runTgt (𝐖) tD oD)[σ j]?).map Prod.fst = some (lm (oT, j))) :
    NodeSimS T code act inProgram outP X (𝐖) passes lm U cT cD yT yD σ (.identity q) tD oT oD vbT vbD lT lD where
  src j x hx hu := by
    have hj : j < (portWordAt (𝐖) q).length := by
      simpa [runSrc, lettersAt] using (List.getElem?_eq_some_iff.mp hx).1
    simp only [runSrc, lettersAt, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.some.injEq] at hx
    subst hx
    refine ⟨lm (oT, j), hsrc j hj hu, WireMove.of_eq rfl, ?_⟩
    rw [movesPerm_srcMoves_occFree T code act inProgram outP X (𝐖) hact _ rfl,
      movesPerm_srcMoves_occFree T code act inProgram outP X (𝐖) hact _ hfree]
  tgt j x hx hu := by
    have hj : j < (portWordAt (𝐖) q).length := by
      simpa [runTgt, lettersAt] using (List.getElem?_eq_some_iff.mp hx).1
    simp only [runTgt, lettersAt, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.some.injEq] at hx
    subst hx
    exact ⟨lm (oT, j), htgt j hj hu, WireMove.of_eq rfl⟩
  top := by
    rw [topCL_occFree code act inProgram outP hact _ rfl, topCL_occFree code act inProgram outP hact _ hfree]
  bands i A B k a b hi := by simp [compPairs] at hi
  leaves st x z hs hnb hlo hhi _ _ :=
    (noLeafStepAt ht (by simp [leavesFrom]) hs hnb hlo hhi).elim

end Sim

/-- **The step of an identity at its construction**: the identity of the port of its string against the legs of the
string with the cups placed later, each letter read through the moved root entry of the identities of the letters
(`BodyInsE.idents`) at the leaf of its identity of legs (`IdSurfB.letters`). -/
theorem Record.nodeInvBody_ident {i o p : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.ident p))
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) :
    Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth Bimg Bpost σ E' hl iD vbD lD hD hlT
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hx := Record.xAt_ident hw he
  obtain ⟨c0, hc0, -⟩ := hw
  have hlet := Record.nodeLetters_dLinkBody (code := code) (hact := hact) (hone := hone) (hσ := hσ)
    HD hnc hrot hS hdR hi hc0 hl
  have hsub := Record.dLinkBody_sub hl
  obtain ⟨hvA, hdA⟩ := Record.dLinkBody_valid hvR hdR hl
  obtain ⟨b, hb, -, hins, hroot⟩ := hl
  rw [Record.partsAt'_ident he] at hb
  cases hb
  obtain ⟨hin, hout, b', hb', hinsAt, -, hlenT⟩ := hlet
  rw [Record.partsAt'_ident he] at hb'
  cases hb'
  have hfree : OccFree (flatten Cat r.program (Bimg.term 𝐊)) = true :=
    occFree_flatten_of_cups _ (BodyInsAt.parts_cups hinsAt (by simp [Body.term, Term.parts]))
  have hlenX : (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length = (𝐗 p).length := by
    have := hlenT o
    rw [hx] at this
    simpa [runTgt, lettersAt, Body.front] using this
  -- the letter `j` of the identity
  have key : ∀ j < (𝐗 p).length, ∃ k0,
      ((runSrc (𝐖) (flatten Cat r.program (Bimg.term 𝐊)) (compressedBase (𝐜𝐃) Pth 0))[j]?).map Prod.fst =
        some k0 ∧
      ((runTgt (𝐖) (flatten Cat r.program (Bimg.term 𝐊)) (compressedBase (𝐜𝐃) Pth 0))[σ j]?).map Prod.fst =
        some k0 ∧ 𝐌 (o, j) = k0 := by
    intro j hj
    obtain ⟨p', q', lo', hi', hm, hwin, hs⟩ := BodyInsE.idents (g := j) hins
      (p := []) (w := []) (q := [Step.tens_l]) (o := o) (ls := [(𝐗 p).length]) (lo := 0) (hi := none)
      (by rw [Record.letterEs'_ident he]; simp [partL]) (by simp [winOK])
      (by simpa using (IdSurfB.leg (K := 𝐊) (w := 𝐗 p) Body.nil hj))
    obtain ⟨⟨pos, w0, q0, oT', kk⟩, he0, hpe, -, hk0⟩ := hroot _ hm
    simp only [Prod.mk.injEq] at hpe hk0
    obtain ⟨rfl, rfl⟩ := hk0
    obtain ⟨h1, h2⟩ := IdSurfB.letters hs Bpost (compressedBase (𝐜𝐃) Pth 0) hvA hdA
    have hbase : compressedBase (𝐜𝐃) (pos ++ q0) 0 =
        compressedBase (flatten Cat r.program ((Bimg.append Bpost).term 𝐊)) (p' ++ q')
          (compressedBase (𝐜𝐃) Pth 0) := by
      rw [hpe]; exact compressedBase_append_of _ _ _ _ _ hsub
    refine ⟨_, by rw [h2]; rfl, by rw [h1]; rfl, ?_⟩
    refine letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext _ hap he0 ?_
    have hlo : lo' ≤ j := by simp [winOK] at hwin; exact hwin.1
    simp [letterAtEntry, identsLetter, hj, hwin, hbase]
  refine ⟨?_, ?_, ?_⟩
  · rw [hx] at hT ⊢
    refine NodeSimS.identOcc hact hT.posAt hfree (fun j hj _ => ?_) (fun j hj _ => ?_)
    · obtain ⟨k0, hs0, -, hm0⟩ := key j (hlenX ▸ hj); rw [hs0, hm0]
    · obtain ⟨k0, -, ht0, hm0⟩ := key j (hlenX ▸ hj); rw [ht0, hm0]
  · exact hin
  · exact hout


/-- **The step of an identity** `.ident p`, in the form of the seated matching of the root: no disc, its construction
and the local tensor in its port from the root entries of the identities of its letters. -/
theorem Record.seatStep_ident {seat : ℕ → ℕ → Prop}
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) :
    ∀ i o p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.ident p) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → seat a o' →
        Record.NodeInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr a o') → seat i o →
      Record.NodeInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o :=
  fun _ _ _ hw he _ _ => ⟨Record.nodeInvDisc_ident he,
    Record.nodeInvBody_ident hw he hext hap hact hone hσ hvR hdR HD hnc hrot hS,
    Record.nodeInvPort_ident hw he hext hap hact HD hnc hrot hS⟩

end SymPlGH.Paper.Section14Record
