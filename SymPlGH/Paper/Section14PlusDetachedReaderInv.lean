module

public import SymPlGH.Paper.Section14PlusDetachedReaderNode
public import SymPlGH.Paper.Section14PlusDiscReaderInv
public import SymPlGH.Paper.Section14PlusDiscLetterMapCover
public import SymPlGH.Paper.Section14PlusDiscNodeStepBody

/-!
# The readers of a detached tree under the letter map of `D⁺` (Section 14.10, Lemma 14.47)

At a node `.detached t w` the letter map reads the letters of the expansion through the entries of one letter at the
local tensors of the disc of the tree (`Record.detachedLetterEs`). A reader of the expansion goes to the copy of its
letter in a local tensor of the disc (`detNode_readers`); the entry of that letter follows the cups placed later with
its local tensor, and the weight before it, which is the first variable of the local tensor in the written-out disc
(`DiscInsE.atom_entry`, `posAt_flatten_sub`). With the keys of the node at the place of its expansion in `D⁺` and the
keys of its disc at the place of the disc in the disc of the root, the reader goes to a reader of the disc of the root
with the same key: the invariant of the node for the readers (`Record.readerInv_detached`), in its disc and in its
construction (C1); a detached tree has no local tensor in its port.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {wt : A → ℕ} (K : Kinds W A)

/-- **The discs and legs of a construction (C1) followed by others** keep their maps of the kinds and the weights
before them. -/
theorem Body.append_sub_atom : ∀ (B R : Body W A) (P : List Step) (a : A), (B.term K).sub P = some (.atom a) →
    ((B.append R).term K).sub P = some (.atom a) ∧ Term.wpre wt ((B.append R).term K) P = Term.wpre wt (B.term K) P
  | .nil, R, P, a, h => by simp only [Body.term] at h; exact absurd h (ident_sub_ne_atom [] a P)
  | .disc d r, R, P, a, h => by
      rcases P with _ | ⟨st, P⟩
      · simp [Body.term, Term.sub] at h
      cases st
      · simp [Body.term, Term.sub] at h
      · simp [Body.term, Term.sub] at h
      · simp only [Body.term, Term.sub] at h
        simp [Body.append, Body.term, Term.sub, Term.wpre, h]
      · simp only [Body.term, Term.sub] at h
        obtain ⟨h1, h2⟩ := Body.append_sub_atom r R P a h
        simp [Body.append, Body.term, Term.sub, Term.wpre, h1, h2]
  | .leg w r, R, P, a, h => by
      rcases P with _ | ⟨st, P⟩
      · simp [Body.term, Term.sub] at h
      cases st
      · simp [Body.term, Term.sub] at h
      · simp [Body.term, Term.sub] at h
      · exact absurd h (by simpa [Body.term, Term.sub] using ident_sub_ne_atom w a P)
      · simp only [Body.term, Term.sub] at h
        obtain ⟨h1, h2⟩ := Body.append_sub_atom r R P a h
        simp [Body.append, Body.term, Term.sub, Term.wpre, h1, h2]

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)} {U : ℕ × ℕ → Prop}
  {Δr : Disc Letter (Section14Composite.Piece P)} {kT kD : List PlusVarKey} {envT : ℕ → List PlusVarKey}
  {envD : ℕ → KeyParts} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The letter entries of a detached tree** whose expansion stands at the leaf `o`. -/
theorem Record.letterEs'_detached {i o : ℕ} {t : RTree} {w : ℕ} {m : Letter} {l : List Item}
    {Δ : Disc Letter (Section14Composite.Piece P)} (he : r.exprs[i]? = some (.detached t w))
    (hE : ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub)
    (hsrc : (K.detached t r.program w).src = [m]) (hl : t.items = some l)
    (hΔ : (Record.partsAt' Cat leg cands K r i).disc = some Δ) :
    (Record.letterEs' Cat K r leg cands ext i o).1 = Record.detEntries Cat K r i t m l Δ o ∧
      (Record.letterEs' Cat K r leg cands ext i o).2.1 =
        prefL [Step.tens_l] (Record.detEntries Cat K r i t m l Δ o) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he', hE]
  unfold Record.detachedLetterEs
  rw [he, hΔ]
  simp only [hsrc, hl]
  exact ⟨trivial, trivial⟩

/-- **The disc of a detached tree** in the family with seams. -/
theorem Record.partsAt'_detached_disc {i : ℕ} {t : RTree} {w : ℕ} (he : r.exprs[i]? = some (.detached t w))
    {Δ : Disc Letter (Section14Composite.Piece P)} (hΔ : (Record.partsAt' Cat leg cands K r i).disc = some Δ) :
    ∃ m, (K.detached t r.program w).src = [m] ∧
      detachedDisc Cat r.program leg i m t (Record.gapPlan Cat K r) = some Δ := by
  rw [Record.partsAt'_detached Cat K r leg cands he] at hΔ
  split at hΔ
  · rename_i m hm
    split at hΔ
    · rename_i Δ' hΔ'
      simp only [discParts, Option.some.injEq] at hΔ
      subst hΔ
      exact ⟨m, hm, hΔ'⟩
    · cases hΔ
  · cases hΔ

/-- **The readers of a detached tree at the entries of its disc**: a reader of the expansion of the node at the leaf
`o` is the letter of an entry of one letter of the node at a local tensor `a` of its disc (path `p`, offset `dl`),
which carries the reader with the variable `mA`, and the key of the variable of the reader among the keys of the node
is the key of the variable of the copy among the keys of the disc. -/
theorem Record.detached_reader_entry {i o : ℕ} {t : RTree} {w : ℕ} (he : r.exprs[i]? = some (.detached t w))
    (hleg : ∀ j o a, rleg i j o a = leg i j o a) (hleaf : ∀ j o a, leafCount (leg i j o a) = 1)
    (hE : ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey) (envK : ℕ → List PlusVarKey)
    (legs : ℕ → Option (List Item × List Item)) (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (penv : ℕ → NodeParts P) (envK' : ℕ → KeyParts)
    (henvT : envT i = nodeTextKeys Cat r.program (rleg) K rotT envK i (.detached t w))
    (henvD : envD i = nodeDiscKeys Cat r.program leg K legs rotD penv envK' i (.detached t w))
    {Δ : Disc Letter (Section14Composite.Piece P)} (hΔ : (Record.partsAt' Cat leg cands K r i).disc = some Δ)
    {vbT : ℕ} {x : ℕ × ℕ} {v : ℕ} (hx : (x, v) ∈ varLetters (Record.xAt Cat K r i) vbT o) :
    ∃ p dl a mA, partL p x.1 (.ext rotOneTag [x.2, dl, x.2]) ∈ (Record.letterEs' Cat K r leg cands ext i o).1 ∧
      (([Step.tens_l], [], (p, x.1, .ext rotOneTag [x.2, dl, x.2])) : LetterEntry) ∈
        (Record.letterEs' Cat K r leg cands ext i o).2.1 ∧
      (Δ.term (𝐊)).sub p = some (.atom a) ∧ (∀ vb' o', ((o' + dl, x.2), vb' + mA) ∈ varLetters a.expr vb' o') ∧
      vbT ≤ v ∧ v - vbT < (envT i).length ∧ Term.wpre (pieceVars (P := P)) (Δ.term (𝐊)) p + mA < (envD i).disc.length ∧
      (envT i)[v - vbT]? = (envD i).disc[Term.wpre (pieceVars (P := P)) (Δ.term (𝐊)) p + mA]? := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨m, hsrc, hD⟩ := Record.partsAt'_detached_disc he hΔ
  have hl0 : rleg i = leg i := funext fun j => funext fun o => funext fun a => hleg j o a
  have hxT : Record.xAt Cat K r i = (Cat.nodePlus r.program leg K (r.exprLegs K)
      (fun j => if j < i then r.plusAt Cat (rleg) K j else none) i (.detached t w)).getD
        (.identity (Cat.emptyAddr r.program, false)) := by
    unfold Record.xAt
    rw [plusAt_eq _ _ _ _ _ hi, he', nodePlus_detached_congr Cat r.program i hl0]
  cases hT : Cat.nodePlus r.program leg K (r.exprLegs K)
      (fun j => if j < i then r.plusAt Cat (rleg) K j else none) i (.detached t w) with
  | none =>
      rw [hxT, hT] at hx
      simp [varLetters] at hx
  | some xT =>
      rw [hxT, hT, Option.getD_some] at hx
      cases hl : t.items with
      | none =>
          simp [PlusCatalogue.nodePlus, hsrc, hl] at hT
      | some l =>
          obtain ⟨p, dl, a, mA, himg, hs, hv, h1, h2, h3, h4⟩ :=
            detNode_readers Cat r.program leg i hleaf K (r.exprLegs K) _ rotT envK legs rotD penv envK' hsrc hl hT hD
              vbT o x v hx
          obtain ⟨hE1, hE2⟩ := Record.letterEs'_detached (o := o) he hE hsrc hl hΔ
          have hxT' : Record.xAt Cat K r i = xT := by rw [hxT, hT, Option.getD_some]
          have himgAt : Record.detImgAt Cat K r i t m l Δ o x = some (p, dl, x.2) := by
            unfold Record.detImgAt
            rw [detNodeImg_congr Cat r.program i hl0, himg]
            simp [hs, isAtomB]
          have hmem : partL p x.1 (.ext rotOneTag [x.2, dl, x.2]) ∈ Record.detEntries Cat K r i t m l Δ o := by
            obtain ⟨hlo, hhi, -⟩ := varLetters_bounds_gen _ _ _ x v hx
            have hb := varLetters_lt_letterBound (Cat.plusProgram r.program) hx
            unfold Record.detEntries
            have := idxEntries_mem (o := o) (nLeaves := leafCount (Record.xAt Cat K r i))
              (bound := letterBound (Cat.plusProgram r.program) (Record.xAt Cat K r i))
              (idx := fun x => (Record.detImgAt Cat K r i t m l Δ o x).map fun _ => Nat.pair x.1 x.2)
              (tgt := fun j => (Record.detImgAt Cat K r i t m l Δ o (Nat.unpair j)).getD ([], 0, 0))
              (x := x) (j := Nat.pair x.1 x.2) (by simp [himgAt]) hlo (by rw [hxT']; exact hhi)
              (by rw [hxT']; exact hb)
            simpa [himgAt] using this
          refine ⟨p, dl, a, mA, hE1 ▸ hmem, ?_, hs, hv, h1, ?_, ?_, ?_⟩
          · rw [hE2]
            exact List.mem_map.mpr ⟨_, hmem, rfl⟩
          · rw [henvT, nodeTextKeys_detached_congr Cat r.program i hl0]; exact h2
          · rw [henvD]; exact h3
          · rw [henvT, henvD, nodeTextKeys_detached_congr Cat r.program i hl0]; exact h4

/-- **The letter map at the entry of one letter of a root entry.** -/
theorem Record.letterMapD'_one (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hone : ∀ base oT args x, extMap base oT rotOneTag args x = extMapOne base oT rotOneTag args x)
    {e0 : LetterEntry} (he0 : e0 ∈ 𝐄) {x : ℕ × ℕ} {dl : ℕ}
    (hk : e0.2.2.2 = (x.1, LetterPart.ext rotOneTag [x.2, dl, x.2])) :
    𝐌 x = (compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 + dl, x.2) := by
  refine letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext _ hap he0 ?_
  unfold letterAtEntry
  rw [hk]
  simp only
  rw [hone]
  exact extMapOne_eq

/-- **A segment at its place stands in the term of the disc of the root.** -/
theorem Record.dLinkBody_term {i o : ℕ} {Pth : List Step} {Bimg Bpost : Body Letter (Section14Composite.Piece P)}
    {σ : ℕ → ℕ} {E' : List LetterEntry} (h : Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E') :
    (Δr.term (𝐊)).sub Pth = some ((Bimg.append Bpost).term (𝐊)) := by
  obtain ⟨-, -, ⟨Pd, q, lam, Bpre, hfam, rfl⟩, -, -⟩ := h
  have hd := FamDiscAt.sub (K := 𝐊) hfam
  cases lam with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, List.append_nil]
      rw [Term.sub_append _ _ _ _ hd]
      simpa [Disc.term] using Body.sub_tensRs (𝐊) Bpre (Bimg.append Bpost)
  | some l =>
      simp only [Option.isSome_some, ite_true]
      rw [List.append_assoc, Term.sub_append _ _ _ _ hd]
      simpa [Disc.term, Term.sub] using Body.sub_tensRs (𝐊) Bpre (Bimg.append Bpost)

/-- **The reader at a root entry of one letter**: a local tensor `a` at the path `Q` of the term of the disc of the
root, carrying a reader at the letter of the offset `dl`, with the root entry of that letter there; the letter map takes
the letter to that reader of the disc of the root, at the variable of the weight before `a` plus `mA`. -/
theorem Record.reader_at_root (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hone : ∀ base oT args x, extMap base oT rotOneTag args x = extMapOne base oT rotOneTag args x)
    {e0 : LetterEntry} (he0 : e0 ∈ 𝐄) {x : ℕ × ℕ} {dl mA : ℕ} {a : Section14Composite.Piece P}
    (hk : e0.2.2.2 = (x.1, LetterPart.ext rotOneTag [x.2, dl, x.2]))
    (hs : (Δr.term (𝐊)).sub (e0.1 ++ e0.2.2.1) = some (.atom a))
    (hv : ∀ vb' o', ((o' + dl, x.2), vb' + mA) ∈ varLetters a.expr vb' o') :
    (𝐌 x, Term.wpre (pieceVars (P := P)) (Δr.term (𝐊)) (e0.1 ++ e0.2.2.1) + mA) ∈ varLetters (𝐜𝐃) 0 0 := by
  rw [Record.letterMapD'_one hext hap hone he0 hk]
  obtain ⟨i1, hpos⟩ := posAt_flatten_sub Cat r.program hs
  exact varLetters_posAt hpos _ (hv _ _)

/-- **The invariant of a detached tree for the readers** (`Record.ReaderInv`): with the legs of the expansion at the
node those of the disc, each a single leaf, the letter entries of the node those of `Record.detachedLetterEs`, read
by `extMapOne`, and the keys of the node those of its expansion and of its disc, every reader of the expansion of the
node goes, under the letter map of `D⁺`, to a reader of the disc of the root with the same key, in its disc and in its
construction (C1). -/
theorem Record.readerInv_detached
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hone : ∀ base oT args x, extMap base oT rotOneTag args x = extMapOne base oT rotOneTag args x)
    {i o : ℕ} {t : RTree} {w : ℕ} (he : r.exprs[i]? = some (.detached t w))
    (hleg : ∀ j o a, rleg i j o a = leg i j o a) (hleaf : ∀ j o a, leafCount (leg i j o a) = 1)
    (hE : ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey) (envK : ℕ → List PlusVarKey)
    (legs : ℕ → Option (List Item × List Item)) (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (penv : ℕ → NodeParts P) (envK' : ℕ → KeyParts)
    (henvT : envT i = nodeTextKeys Cat r.program (rleg) K rotT envK i (.detached t w))
    (henvD : envD i = nodeDiscKeys Cat r.program leg K legs rotD penv envK' i (.detached t w)) :
    Record.ReaderInv Cat K r leg cands ext extMap U Δr kT kD envT envD i o := by
  have hbody : (envD i).body = (envD i).disc := by
    rw [henvD]
    simp only [nodeDiscKeys]
    split <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · -- the disc
    intro iT vbT _ hTs Pth F σ E' hL hDs x v _ hx
    obtain ⟨Δ, hΔ, hfam, hins, hroot⟩ := hL
    obtain ⟨p, dl, a, mA, hmem, -, hs, hv, h1, h2, h3, h4⟩ :=
      Record.detached_reader_entry he hleg hleaf hE rotT envK legs rotD penv envK' henvT henvD hΔ hx
    obtain ⟨e', he', hsF, hwF, -, hk⟩ := DiscInsE.atom_entry (wt := pieceVars (P := P))
      (pieceVars_cup Cat r.program) hins _ hmem rfl a (by simpa [partL] using hs)
    obtain ⟨e0, he0, hpath, -, hk0⟩ := hroot e' he'
    have hFt := FamDiscAt.sub (K := 𝐊) hfam
    have hs0 : (Δr.term (𝐊)).sub (e0.1 ++ e0.2.2.1) = some (.atom a) := by
      rw [hpath, Term.sub_append _ _ _ _ hFt]; exact hsF
    have hk0' : e0.2.2.2 = (x.1, LetterPart.ext rotOneTag [x.2, dl, x.2]) := by rw [hk0, hk]; rfl
    refine ⟨_, Record.reader_at_root hext hap hone he0 hk0' hs0 hv, ?_⟩
    obtain ⟨iD, hposF⟩ := posAt_flatten_sub Cat r.program hFt
    have hK := hDs iD _ hposF (Term.wpre (pieceVars (P := P)) (Δ.term (𝐊)) p + mA) h3
    have hT := hTs (v - vbT) h2
    rw [show vbT + (v - vbT) = v by omega] at hT
    rw [hpath, Term.wpre_append _ _ _ _ hFt, hwF]
    simp only [partL, List.nil_append]
    rw [Nat.add_assoc, hK, hT, h4]
  · -- the construction (C1)
    intro iT vbT _ hTs Pth Bimg Bpost σ E' hL hDs x v _ hx
    have hterm := Record.dLinkBody_term hL
    obtain ⟨b, hb, -, hins, hroot⟩ := hL
    have hΔex : ∃ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ := by
      rw [Record.partsAt'_detached Cat K r leg cands he] at hb ⊢
      split at hb
      · split at hb
        · exact ⟨_, rfl⟩
        · cases hb
      · cases hb
    obtain ⟨Δ, hΔ⟩ := hΔex
    rw [Record.detached_body Cat K r leg cands he hΔ, Option.some.injEq] at hb
    subst hb
    obtain ⟨p, dl, a, mA, -, hmem, hs, hv, h1, h2, h3, h4⟩ :=
      Record.detached_reader_entry he hleg hleaf hE rotT envK legs rotD penv envK' henvT henvD hΔ hx
    obtain ⟨e', he', hsB, hwB, -, hk⟩ := BodyInsE.atom_entry (wt := pieceVars (P := P))
      (pieceVars_cup Cat r.program) hins _ hmem rfl a (by simpa [Body.term, Term.sub] using hs)
    obtain ⟨e0, he0, hpath, -, hk0⟩ := hroot e' he'
    obtain ⟨hsA, hwA⟩ := Body.append_sub_atom (wt := pieceVars (P := P)) (𝐊) Bimg Bpost _ a hsB
    have hs0 : (Δr.term (𝐊)).sub (e0.1 ++ e0.2.2.1) = some (.atom a) := by
      rw [hpath, Term.sub_append _ _ _ _ hterm]; exact hsA
    have hk0' : e0.2.2.2 = (x.1, LetterPart.ext rotOneTag [x.2, dl, x.2]) := by rw [hk0, hk]
    refine ⟨_, Record.reader_at_root hext hap hone he0 hk0' hs0 hv, ?_⟩
    obtain ⟨iD, hposB⟩ := posAt_flatten_sub Cat r.program hterm
    have hK := hDs iD _ hposB (Term.wpre (pieceVars (P := P)) (Δ.term (𝐊)) p + mA) (by rw [hbody]; exact h3)
    have hT := hTs (v - vbT) h2
    rw [show vbT + (v - vbT) = v by omega] at hT
    rw [hpath, Term.wpre_append _ _ _ _ hterm, hwA, hwB]
    simp only [Body.term, List.cons_append, List.nil_append, Term.wpre]
    rw [Nat.add_assoc, hK, hT, h4, hbody]
  · -- no local tensor in the port
    intro iT vbT _ _ Pth t' hL
    obtain ⟨ht, -⟩ := hL
    rw [Record.partsAt'_detached Cat K r leg cands he] at ht
    split at ht
    · split at ht
      · simp [discParts] at ht
      · cases ht
    · cases ht

end SymPlGH.Paper.Section14Record
