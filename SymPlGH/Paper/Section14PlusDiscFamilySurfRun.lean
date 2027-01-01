module

public import SymPlGH.Paper.Section14PlusDiscFamilySurf
public import SymPlGH.Paper.Section14PlusDiscLetterMove
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeedBase
public import SymPlGH.Paper.Section14PlusDiscFamilyBandIds
public import SymPlGH.Paper.Section14PlusExpandAt
public import SymPlGH.Paper.Section14DiscBitsComp

/-! # Reading a visible front letter in the final flattened disc -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Evaluation.Odd.Record

section Family

variable {W A : Type} {K : Kinds W A}

mutual
theorem FamDiscAt.valid : ∀ {d : Disc W A} {p : List Step} {e : Disc W A},
    FamDiscAt d p e → d.Valid K → e.Valid K
  | _, _, _, .self, h => h
  | _, _, _, .body g, h => FamDiscAtB.valid g h.1
  | _, _, _, .bodyL g, h => FamDiscAtB.valid g h.1
  | _, _, _, .wrap g, h => FamDiscAt.valid g h.1
  | _, _, _, .pairing g, h => FamDiscAt.valid g h.1
  | _, _, _, .bendFront g, h => FamDiscAt.valid g h.1

theorem FamDiscAtB.valid : ∀ {b : Body W A} {p : List Step} {e : Disc W A},
    FamDiscAtB b p e → b.Valid K → e.Valid K
  | _, _, _, .disc g, h => FamDiscAt.valid g h.1
  | _, _, _, .discR g, h => FamDiscAtB.valid g h.2
  | _, _, _, .legR g, h => FamDiscAtB.valid g h
end

theorem SurfAt.disc {d : Disc W A} {p : List Step} {j k : ℕ} (hs : SurfAt K d p j k) :
    ∃ e, FamDiscAt d p e ∧ j < (e.front K).length := by
  induction hs with
  | root _ _ h => exact ⟨_, .self, h⟩
  | left _ _ _ ih =>
    obtain ⟨e, he, hj⟩ := ih
    exact ⟨e, .body (.disc he), hj⟩
  | right _ _ _ ih =>
    obtain ⟨e, he, hj⟩ := ih
    exact ⟨e, .body (.discR (.disc he)), hj⟩

end Family

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" d:arg => flatten Cat ws (Disc.term (𝐊) d)
local notation "𝔻" => Disc Letter (Piece P)

/-- Each part denotes a map on its stated words. The target lengths therefore
agree at every starting leaf, without a typing assumption on the whole term. -/
theorem PartsDen.runTgt_length {t : Term Letter (Piece P)}
    (hd : PartsDen Cat ws t) (o : ℕ) :
    (runTgt (𝐖) (flatten Cat ws t) o).length = (t.tgt (𝐊)).length := by
  induction t generalizing o with
  | atom a =>
    exact (piece_lengths Cat ws (hd.1 a (by simp [Term.parts])).1 o).2
  | ident w => exact bandIds_tgt Cat ws w (partsDen_ident_iff.mp hd) o
  | comp f g _ ih => exact ih (partsDen_comp_iff.mp hd).2 _
  | tensor f g ihf ihg =>
    obtain ⟨hf,hg⟩ := partsDen_tensor_iff.mp hd
    rw [flatten, runTgt, List.length_append, ihf hf, ihg hg, Term.tgt, List.length_append]

variable {d root : 𝔻} {p path : List Step} {j k : ℕ}

theorem PartsDen.front_length (hd : PartsDen Cat ws (d.term (𝐊))) (hv : d.Valid (𝐊)) (o : ℕ) :
    (runTgt (𝐖) (𝐅 d) o).length = (d.front (𝐊)).length := by
  rw [hd.runTgt_length, (Disc.term_typed (𝐊) d hv).2.2]

theorem FamDiscAt.partsDen (h : FamDiscAt root p d) (hd : PartsDen Cat ws (root.term (𝐊))) :
    PartsDen Cat ws (d.term (𝐊)) :=
  partsDen_at_sub hd (FamDiscAt.sub h)

theorem FamDiscAt.front_length (h : FamDiscAt root p d) (hv : root.Valid (𝐊))
    (hd : PartsDen Cat ws (root.term (𝐊))) (o : ℕ) :
    (runTgt (𝐖) (𝐅 d) o).length = (d.front (𝐊)).length :=
  (h.partsDen hd).front_length (h.valid hv) o

/-- A visible local target is the global target in the indicated slot. -/
theorem SurfAt.run_of_lengths (hs : SurfAt (𝐊) d path j k)
    (hlen : ∀ p e, FamDiscAt d p e → ∀ o, (runTgt (𝐖) (𝐅 e) o).length = (e.front (𝐊)).length) (o : ℕ) :
    ((compressedSub (𝐅 d) path).bind fun u => (runTgt (𝐖) u (compressedBase (𝐅 d) path o))[j]?) =
      (runTgt (𝐖) (𝐅 d) o)[k]? := by
  induction hs generalizing o with
  | root => simp only [compressedSub, compressedBase, Option.bind_some]
  | @left a P' j k p b h ih =>
    have ha := hlen _ a (.body (.disc .self)) o
    simp only [cupFrame, Disc.term, Body.term, flatten, compressedSub, compressedBase, runTgt]
    rw [List.getElem?_append_left (by rw [ha]; exact h.bound)]
    exact ih (fun q e he => hlen _ _ (.body (.disc he))) o
  | @right b P' j k p a h ih =>
    have ha := hlen _ a (.body (.disc .self)) o
    have hb := hlen _ b (.body (.discR (.disc .self))) (o + leafCount (𝐅 a))
    simp only [cupFrame, Disc.term, Body.term, flatten, compressedSub, compressedBase, runTgt]
    rw [List.getElem?_append_right (by rw [ha]; omega), ha, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hb]; exact h.bound)]
    exact ih (fun q e he => hlen _ _ (.body (.discR (.disc he)))) _

theorem SurfAt.run (hs : SurfAt (𝐊) d path j k) (hv : d.Valid (𝐊)) (hd : PartsDen Cat ws (d.term (𝐊)))
    (o : ℕ) :
    ((compressedSub (𝐅 d) path).bind fun u => (runTgt (𝐖) u (compressedBase (𝐅 d) path o))[j]?) =
      (runTgt (𝐖) (𝐅 d) o)[k]? :=
  hs.run_of_lengths (fun _ _ h => h.front_length hv hd) o

/-- The same reading from the path of a disc in the root, with the caller's
initial leaf carried along both parts of the path. -/
theorem SurfAt.run_at (hs : SurfAt (𝐊) d path j k) (h : FamDiscAt root p d)
    (hv : root.Valid (𝐊)) (hd : PartsDen Cat ws (root.term (𝐊))) (o : ℕ) :
    ((compressedSub (𝐅 root) (p ++ path)).bind fun u =>
      (runTgt (𝐖) u (compressedBase (𝐅 root) (p ++ path) o))[j]?) =
      (runTgt (𝐖) (𝐅 d) (compressedBase (𝐅 root) p o))[k]? := by
  have hp : compressedSub (𝐅 root) p = some (𝐅 d) := compressedSub_flatten (FamDiscAt.sub h)
  rw [compressedSub_append path hp, compressedBase_append_at path hp]
  exact hs.run (h.valid hv) (h.partsDen hd) _

theorem SurfAt.letter (hs : SurfAt (𝐊) d path j k) (hv : d.Valid (𝐊))
    (hd : PartsDen Cat ws (d.term (𝐊))) (o : ℕ) :
    ∃ e x, FamDiscAt d path e ∧ j < (e.front (𝐊)).length ∧
      compressedSub (𝐅 d) path = some (𝐅 e) ∧
      (runTgt (𝐖) (𝐅 e) (compressedBase (𝐅 d) path o))[j]? = some x ∧
      (runTgt (𝐖) (𝐅 d) o)[k]? = some x := by
  obtain ⟨e,he,hj⟩ := hs.disc
  have hsub : compressedSub (𝐅 d) path = some (𝐅 e) := compressedSub_flatten (FamDiscAt.sub he)
  have hk : k < (runTgt (𝐖) (𝐅 d) o).length := by rw [hd.front_length hv]; exact hs.bound
  refine ⟨e, _, he, hj, hsub, ?_, List.getElem?_eq_getElem hk⟩
  have hr := hs.run hv hd o
  rw [hsub, Option.bind_some, List.getElem?_eq_getElem hk] at hr
  exact hr

/-- Reading an enclosing front entry whose path has been prefixed by the
path of the final disc in the root. The two path components may be split
differently in the root entry. -/
theorem SurfAt.letterAtEntry {off g lo oT : ℕ} {hi : Option ℕ} {ls : List ℕ} {x : ℕ × ℕ}
    {e : LetterEntry} (hs : SurfAt (𝐊) d path (off + g) k) (h : FamDiscAt root p d)
    (hv : root.Valid (𝐊)) (hd : PartsDen Cat ws (root.term (𝐊)))
    (he : e.1 ++ e.2.2.1 = p ++ path) (hk : e.2.2.2 = (oT, LetterPart.front ls off lo hi))
    (ho : oT ≤ x.1) (hg : identsLetter ls (x.1 - oT) x.2 = some g) (hw : winOK lo hi g = true)
    (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)) :
    Section14Composite.letterAtEntry (𝐖) (𝐅 root) extMap e x =
      ((runTgt (𝐖) (𝐅 d) (compressedBase (𝐅 root) p 0))[k]?).map Prod.fst := by
  simp only [Section14Composite.letterAtEntry, he, hk, ho, ↓reduceIte, hg, Option.bind_some,
    hw, hs.run_at h hv hd 0]


end SymPlGH.Paper.Section14Composite
