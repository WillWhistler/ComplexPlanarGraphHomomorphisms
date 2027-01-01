module

public import SymPlGH.Paper.Section14PlusDiscLetterMapCover
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLoc
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeCup
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupIdent
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupNode

/-!
# The letter map at the leaf parts of `D⁺` (Section 14.10, Lemma 14.47)

Where the root entries of the letter map cover no letter twice, the letter map `Record.letterMapD'` at a letter covered
by a root entry is the letter that entry gives. For the entries of the parts standing at single leaves of the disc of
the root (a local tensor, the letters of a cup, the nested cups of ports, identities of ports) this gives the boundary
images the matching of a node needs, and with them the interface `NodeSim` of the node at the letter map:

* a local tensor, the same compressed expression in both texts (`NodeSim.loc_letterMapD'`);
* a cup of `D⁺` and the cups of the ports of its string (`NodeSim.cup_letterMapD'`);
* nested cups of ports and the cups of their letters (`NodeSim.cups_letterMapD'`);
* an identity of `D⁺` and the identities of the ports of its string (`NodeSim.ident_letterMapD'`), and identities of
  ports with the identities of their letters (`NodeSim.idents_letterMapD'`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {pos q : List Step} {w : Word} {oT oD : ℕ} {cD : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap cD

section Lookups

variable (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
  (hap : 𝐄.Pairwise (CoverApart extCov))
include hext hap

/-- **The letter map at a letter of a local tensor**: the letter at the same place of the local tensor at the leaf of the
entry in `cD`. -/
theorem letterMapD'_loc_apart {n : ℕ} (he : (pos, w, (q, oT, LetterPart.loc n)) ∈ 𝐄)
    (hbase : compressedBase cD (pos ++ q) 0 = oD) {x : ℕ × ℕ} (hlo : oT ≤ x.1) (hhi : x.1 < oT + n) :
    𝐌 x = (oD + (x.1 - oT), x.2) := by
  refine letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext cD hap he ?_
  simp only [letterAtEntry, hbase]
  exact ite_eq_left ⟨hlo, hhi⟩

/-- **The letter map at a letter of a cup of `D⁺`**: the letter `i` of the cup from `st` on goes to the cup of its
letter, the letter `2 (i - st)` of the cup at the leaf of the entry in `cD`. -/
theorem letterMapD'_cup_apart {len st : ℕ} (he : (pos, w, (q, oT, LetterPart.cup len st)) ∈ 𝐄)
    (hbase : compressedBase cD (pos ++ q) 0 = oD) {i : ℕ} (hlo : st ≤ i) (hhi : i < st + len) :
    𝐌 (oT, i) = (oD + 2 * (i - st), 0) := by
  refine letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext cD hap he ?_
  simp only [letterAtEntry, hbase]
  exact ite_eq_left ⟨trivial, hlo, hhi⟩

/-- **The letter map at a letter of nested cups of ports**: the letter with the index `g` in the nested cups goes to the
letter `2 g` of the cups of the letters at the leaf of the entry in `cD`. -/
theorem letterMapD'_cups_apart {ls : List ℕ} (he : (pos, w, (q, oT, LetterPart.cups ls)) ∈ 𝐄)
    (hbase : compressedBase cD (pos ++ q) 0 = oD) {x : ℕ × ℕ} {g : ℕ} (hg : cupGroupIndex ls oT x = some g) :
    𝐌 x = (oD + 2 * g, 0) := by
  refine letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext cD hap he ?_
  simp only [letterAtEntry, hbase, hg, Option.map_some]

/-- **The letter map at a letter of identities of ports** with the open window from `0`: the letter with the letter
number `g` goes to the identity of the letter `g` at the leaf of the entry in `cD`. -/
theorem letterMapD'_idents_apart {ls : List ℕ} (he : (pos, w, (q, oT, LetterPart.idents ls 0 none)) ∈ 𝐄)
    (hbase : compressedBase cD (pos ++ q) 0 = oD) {x : ℕ × ℕ} {g : ℕ} (hx : oT ≤ x.1)
    (hg : identsLetter ls (x.1 - oT) x.2 = some g) :
    𝐌 x = (oD + g, 0) := by
  refine letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext cD hap he ?_
  simp [letterAtEntry, hbase, hx, hg, winOK]

end Lookups

variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {cT : CExpr P.R.signature} {yT yD : List (Fin d)} {oT oD iT iD vbT vbD : ℕ} {lT lD : H}

local notation "𝐍" => NodeSim T code act inProgram outP X 𝐖 passes 𝐌 U cT cD yT yD

/-- **A local tensor at the letter map**: a local tensor `e` at the leaf `oT` of `cT`, whose root entry lies at the
leaf `oD` of `cD` where `e` stands too, with the same variables. -/
theorem NodeSim.loc_letterMapD' {e : CExpr P.R.signature} {l : H}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (he : (pos, w, (q, oT, LetterPart.loc (leafCount e))) ∈ 𝐄) (hbase : compressedBase cD (pos ++ q) 0 = oD)
    (ht : PosAt cT e oT iT vbT) (hd : PosAtL outP 1 cD e oD iD vbD l)
    (hseg : (yT.drop vbT).take (nVars e) = (yD.drop vbD).take (nVars e))
    (hsel : ∀ f, selAfterOcc f e = false) :
    𝐍 e e oT oD vbT vbD l l :=
  NodeSim.wireLoc ht hd hseg (fun _ hlo hhi _ => letterMapD'_loc_apart hext hap he hbase hlo hhi) hsel

/-- **A cup at the letter map**: the cup of the port `p` at the leaf `oT` of `cT`, whose root entry (the letters of the
cup from `0` on) lies at the leaf `oD` of `cD` where the cups of the single-letter ports `ps` of its string stand. -/
theorem NodeSim.cup_letterMapD' {p : ℕ × Bool} {ps : List (ℕ × Bool)} {len : ℕ}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (he : (pos, w, (q, oT, LetterPart.cup len 0)) ∈ 𝐄) (hbase : compressedBase cD (pos ++ q) 0 = oD)
    (hlen : ps.length ≤ len)
    (ht : PosAt cT (.cup p) oT iT vbT) (hd : PosAtL outP 1 cD (Cat.cupPorts r.program ps) oD iD vbD lD)
    (hact : ∀ t, act t 1 = 1) (hp : ∀ q ∈ ps, (portWordAt 𝐖 q).length = 1)
    (hn : (portWordAt 𝐖 p).length = ps.length) :
    𝐍 (.cup p) (Cat.cupPorts r.program ps) oT oD vbT vbD lT lD :=
  NodeSim.wireCup ht hd hact hp hn fun i hi _ => by
    rw [letterMapD'_cup_apart hext hap he hbase (Nat.zero_le i) (by omega), Nat.sub_zero]

/-- **Nested cups of ports at the letter map**: the cups of the ports `ps` at the leaf `oT` of `cT`, whose root entry
(`LetterPart.cups` of their letter counts) lies at the leaf `oD` of `cD` where the cups of the single-letter ports `qs`
stand. -/
theorem NodeSim.cups_letterMapD' {ps qs : List (ℕ × Bool)}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (he : (pos, w, (q, oT, LetterPart.cups (cupGroupLens 𝐖 ps))) ∈ 𝐄)
    (hbase : compressedBase cD (pos ++ q) 0 = oD)
    (ht : PosAt cT (Cat.cupPorts r.program ps) oT iT vbT)
    (hd : PosAtL outP 1 cD (Cat.cupPorts r.program qs) oD iD vbD lD)
    (hact : ∀ t, act t 1 = 1) (hp : ∀ q ∈ qs, (portWordAt 𝐖 q).length = 1)
    (hn : (cupGroupLens 𝐖 ps).sum = qs.length) :
    𝐍 (Cat.cupPorts r.program ps) (Cat.cupPorts r.program qs) oT oD vbT vbD lT lD :=
  NodeSim.wireCups ht hd hact hp hn fun _ _ hg _ => letterMapD'_cups_apart hext hap he hbase hg

/-- **An identity at the letter map**: the identity of the port `p` at the leaf `oT` of `cT`, whose root entry (the
identity of its `len` letters, the window open from `0`) lies at the leaf `oD` of `cD` where the identities of the
single-letter ports `ps` of its string stand. -/
theorem NodeSim.ident_letterMapD' {p : ℕ × Bool} {ps : List (ℕ × Bool)} {len : ℕ}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (he : (pos, w, (q, oT, LetterPart.idents [len] 0 none)) ∈ 𝐄) (hbase : compressedBase cD (pos ++ q) 0 = oD)
    (hlen' : ps.length ≤ len)
    (hact : ∀ t, act t 1 = 1) (ht : PosAt cT (.identity p) oT iT vbT)
    (hlen : ps.length = (portWordAt 𝐖 p).length) (hone : ∀ q ∈ ps, (portWordAt 𝐖 q).length = 1) :
    𝐍 (.identity p) (Cat.idPorts r.program ps) oT oD vbT vbD lT lD :=
  NodeSim.wireIdent Cat r.program hact ht hlen hone fun j hj _ => by
    have h := letterMapD'_idents_apart (x := (oT, j)) (g := j) hext hap he hbase (le_refl oT)
      (by simp [identsLetter]; omega)
    simpa using h

/-- **Identities of ports at the letter map**: the identities of the ports `ps` at the leaf `oT` of `cT`, whose root
entry (their letter counts, the window open from `0`) lies at the leaf `oD` of `cD` where the identities of the
single-letter ports `qs` stand. -/
theorem NodeSim.idents_letterMapD' {ps qs : List (ℕ × Bool)}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (he : (pos, w, (q, oT, LetterPart.idents (portLens 𝐖 ps) 0 none)) ∈ 𝐄)
    (hbase : compressedBase cD (pos ++ q) 0 = oD)
    (hact : ∀ t, act t 1 = 1) (ht : PosAt cT (Cat.idPorts r.program ps) oT iT vbT)
    (hlen : (portLens 𝐖 ps).sum = qs.length) (hone : ∀ q ∈ qs, (portWordAt 𝐖 q).length = 1) :
    𝐍 (Cat.idPorts r.program ps) (Cat.idPorts r.program qs) oT oD vbT vbD lT lD :=
  NodeSim.wireIdents Cat r.program hact ht hlen hone fun _ _ hx hg _ =>
    letterMapD'_idents_apart hext hap he hbase hx hg

end SymPlGH.Paper.Section14Record
