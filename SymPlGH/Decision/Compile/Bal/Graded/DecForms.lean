module

public import SymPlGH.Decision.Compile.Bal.Graded.CutIn
public import SymPlGH.Decision.Compile.Bal.Graded.DecKron
public import SymPlGH.Decision.Spaces.Graded.GDec

/-!
# The forms of the decoding through the bridges and the grading

Section 44 with Section 43 and Theorem 44.4.

Forms of the maps of the decoding of a map of the original problem: the insertion of `a_i` and `a_k` at the two
ends (`ambGT` of `GradForms`, `Cut.ambG`), unbending along a strand (`ubT` of `GradForms`, `GStrand.unbend`) and a
matrix beside two identities (`KT`, `I_m ⊗ F ⊗ I_n`). At the bridges and letters read by the listed codes and slots
and at the strands of the grading letters these forms read the maps (`rd_ambGT`, `rd_ubT`, through the readings of
`GradReads`; `pushes_KT`).

**The decoding entries** (`decEnts`) of a column word and a tested word of the original problem, given by their code
lists, at a decoding slot `ℓ` and a column slot `r`: for all end indices `i`, `k` and paths of the two words, the
words of input letters of the cut letters of the paths; at equal irreducible strings of the first-rule procedure,
every pair of summands of the presentations of the conjugated objects and every pair of blocks of the encodings of
their words, the tested spaces of the blocks, the sizes `m = |D_i|` and `n = |V_{w'} D'_k|` of the identities beside
the tested map, and the token lists of the left factor `M_ℓ · (post) · (I ⊗ q^† ⊗ I)` and of the right factor
`(I ⊗ p ⊗ I) · (pre) · M_r`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded FactorsC

/-- **A matrix beside two identities**: the tokens of `I_m ⊗ F ⊗ I_n` from those of `F`. -/
def KT (m n : ℕ) (F : List MTok) : List MTok := [(1, m, 0)] ++ (F ++ [(1, n, 0)] ++ [(3, 0, 0)]) ++ [(3, 0, 0)]

/-- If a token expression pushes to an `r × c` matrix `X`, its form `KT m n` pushes to `X` placed
    between identities of sizes `m` and `n`. -/
theorem pushes_KT {mat : ℕ → FM} {rows cols : ℕ → ℕ} {F : List MTok} {r c : ℕ} {X : FM}
    (h : Pushes mat rows cols F (r, c, X)) (m n : ℕ) :
    Pushes mat rows cols (KT m n F) (m * (r * n), m * (c * n), fkronI m n r c X) := by
  unfold KT fkronI
  exact Pushes.kron (Pushes.idm m 0) (Pushes.kron h (Pushes.idm n 0) 0 0) 0 0

/-- An entry of the decoding: the tested spaces of two blocks, the sizes of the identities beside the tested map
and the token lists of the left and the right factor. -/
abbrev DecE := ((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × ℕ) × (List MTok × List MTok)

/-- The size of the source word of the tested space of an entry. -/
def decRU (s : Shape) (e : DecE) : ℕ := s.csz (s.rl (s.odec e.1.1.1) ++ s.sl (s.canonS e.1.1.2))

/-- The size of the target word of the tested space of an entry. -/
def decRV (s : Shape) (e : DecE) : ℕ := s.csz (s.rl (s.odec e.1.2.1) ++ s.sl (s.canonS e.1.2.2))

/-- **The decoded value of an entry** at a map `F` of its tested space and two outer factors:
`N (I_m ⊗ F ⊗ I_n) R`. -/
def decVal (s : Shape) (e : DecE) (rr cc : ℕ) (N R F : FM) : FM :=
  fmul rr (e.2.1.1 * (decRV s e * e.2.1.2)) cc N (fmul (e.2.1.1 * (decRV s e * e.2.1.2))
    (e.2.1.1 * (decRU s e * e.2.1.2)) cc (fkronI e.2.1.1 e.2.1.2 (decRV s e) (decRU s e) F) R)

section Entries

variable (s : Shape) (g : GPart)

/-- **The map before the tested block** of the decoding: `phiW_X ; ambG ; D_i (J_p ; nmap ; A M ; j_u V) D'_k ;
D_i α`, at the summand form `tu`. -/
def decPre (la : List ℕ) (i k : ℕ) (p : List ℕ) (eX : List ℕ) (Mt : TM × List TM × List ℕ) (Sv : StrandC)
    (tu : TM) : TM :=
  let V := ltabOf s g
  let lA := noL V g.lets g.fac g.ans eX
  tcomp (phiWC V la) (tcomp (ambGT V g.brg i k (rlC (fltC la)))
    (tcomp (V.twl [dC g.brg i] (V.twr (tcomp (JT V g.brg (fltC la) i k p)
      (tcomp (nmapT V g.lets g.fac g.ans eX) (tcomp (V.twl lA Mt.1)
        (tcomp (V.tassoc lA Mt.2.2 Sv.1) (V.twr tu Sv.1))))) [dPC g.brg k]))
      (V.twl [dC g.brg i] (V.tassoc tu.2.1 Sv.1 [dPC g.brg k]))))

/-- **The map after the tested block** of the decoding: `D_i α^* ; D_i (unbend j_v^* ; α ; B L^* ; nmap^* ;
J_q^*) D'_k ; ambG^* ; phiW_Y^*`, at the summand form `tv`. -/
def decPost (lY : List ℕ) (i k : ℕ) (q : List ℕ) (eY : List ℕ) (Lt : TM × List TM × List ℕ) (Sv : StrandC)
    (tv : TM) : TM :=
  let V := ltabOf s g
  let lB := noL V g.lets g.fac g.ans eY
  tcomp (V.twl [dC g.brg i] (V.tassoc tv.2.1 Sv.1 [dPC g.brg k]))
    (tcomp (V.twl [dC g.brg i] (V.twr (tcomp (ubT V (tadj tv) (lB ++ Lt.2.2) Sv.1 Sv.2.1 Sv.2.2.2)
      (tcomp (V.tassoc lB Lt.2.2 Sv.1) (tcomp (V.twl lB (tadj Lt.1))
        (tcomp (tadj (nmapT V g.lets g.fac g.ans eY)) (tadj (JT V g.brg (fltC lY) i k q)))))) [dPC g.brg k]))
      (tcomp (tadj (ambGT V g.brg i k (rlC (fltC lY)))) (tadj (phiWC V lY))))

/-- The decoding entries at two paths with the end indices `i`, `k`. -/
def decEntsAt (bas : List ℕ) (la lY : List ℕ) (ℓ r : ℕ) (i k : ℕ) (p q : List ℕ) : List DecE :=
  let V := ltabOf s g
  let eX := pathEnts g.ans g.brg (fltC la) i k p
  let eY := pathEnts g.ans g.brg (fltC lY) i k q
  let x := nsL g.fac g.ans eX
  let y := nsL g.fac g.ans eY
  let rx := reducePath g.fac x
  let ry := reducePath g.fac y
  if rx.2 = ry.2 then
    let Mt := pathT V g.lets g.wraps g.rules g.fac rx.1 x
    let Lt := pathT V g.lets g.wraps g.rules g.fac ry.1 y
    let Sv := strandOf V g.lets rx.2
    let m := szL V.dimC [dC g.brg i]
    let n := szL V.dimC (Sv.1 ++ [dPC g.brg k])
    (pairsT V (noJ V g.lets g.wraps g.fac g.ans eX) Mt.2.1).flatMap fun tu =>
      (pairsT V (pairsT V (noJ V g.lets g.wraps g.fac g.ans eY) Lt.2.1) (pvT V g.lets g.wraps rx.2)).flatMap
        fun tv => (encBlocks s bas tu.2.1).flatMap fun pb => (encBlocks s bas tv.2.1).map fun qb =>
          (((pb.1, pb.2.1), (qb.1, qb.2.1)), (m, n),
            ([(0, ℓ, 0)] ++ (decPost s g lY i k q eY Lt Sv tv).2.2 ++ [(2, 0, 0)] ++
                KT m n (qb.2.2 ++ [(4, 0, 0)]) ++ [(2, 0, 0)],
              KT m n pb.2.2 ++ ((decPre s g la i k p eX Mt Sv tu).2.2 ++ [(0, r, 0)] ++ [(2, 0, 0)]) ++
                [(2, 0, 0)]))
  else []

/-- **The decoding entries** of a column word and a tested word of the original problem (Section 44),
given by their code lists, at the decoding slot `ℓ` and the column slot `r`. -/
def decEnts (bas : List ℕ) (la lY : List ℕ) (ℓ r : ℕ) : List DecE :=
  let nb := g.brg.length
  (List.range nb).flatMap fun i => (List.range nb).flatMap fun k =>
    (allPaths nb (fltC la).length).flatMap fun p => (allPaths nb (fltC lY).length).flatMap fun q =>
      decEntsAt s g bas la lY ℓ r i k p q

end Entries

/-! ### The forms read the maps -/

section Reads

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {g : GPart}

local notation "Rd" => Reads M.r (s.mat A) s.rows s.cols
local notation "VV" => ltabOf s g

variable {κo Λo : Type} {Ro : κo → M.C} {Do : Λo → M.C} {br : Bridges M.d Ro Do} {lc : Λo ⊕ κo → ℕ}
  {idx : br.I → ℕ} (H : CutRd Dt g br lc idx)
include H

/-- **The form of the insertion at the two ends reads it.** -/
theorem CutRd.rd_ambGT (w : List (Λo ⊕ κo)) (i k : br.I) :
    Rd (ambGT VV g.brg (idx i) (idx k) (rlC (w.map lc)))
      (Spaces.Graded.Cut.ambG (X := Spaces.Graded.Cut.realL Ro Do w) (br.a i) (br.a k)) :=
  (GradRd.BrgRd.of_cut_rd H).rd_ambGT w i k

end Reads

section Strand

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {g : GPart}

local notation "Rd" => Reads M.r (s.mat A) s.rows s.cols
local notation "VV" => ltabOf s g

/-- **The unbending form reads the unbending along the strand of a string.** -/
theorem BrAll.rd_ubT (Z : BrAll M Dt g) (u : List (GLetter Z.Φ.n)) {X B : M.C} (gB : GoodOb M.r (nO s g) B)
    {lB : List ℕ} (hB : M.r.ol B = lB) {t : TM}
    {h : X ⟶ B ⊗ ((Spaces.Graded.strS Z.ltr u).V ⊗ (Spaces.Graded.strS Z.ltr u).Vb)} (ht : Rd t h) :
    Rd (ubT VV t lB (strandOf VV g.lets (u.map (cl Z.Φ))).1 (strandOf VV g.lets (u.map (cl Z.Φ))).2.1
      (strandOf VV g.lets (u.map (cl Z.Φ))).2.2.2) ((Spaces.Graded.strS Z.ltr u).unbend h) :=
  (GradRd.LetRd.ofBrAll Z).rd_ubT u gB hB ht

end Strand

end SymPlGH.Decision.Compile.Bal.Graded
