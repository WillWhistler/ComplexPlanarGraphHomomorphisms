module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreBlocksReached

/-!
# The segment of an island core in the definitions of the fold at the data of the core

Lemma 14.36, at the lifts of the letters (Section 14).

When the definitions `pre` of the fold carry, from the index `placeBase` of the core `i` of the walk, its segment at
the programs of the data of the blocks on the environment of the walk (`coreSeg` at `routeCoreEnvProgs`), they carry
there its definitions at the data of the core (`routeCoreBlocks_place`): the core being `(pc, U, a, ρc)`, the
definitions from the index of the core, one block per visit of the walk of `U`, are the definitions of the site of `U`
at its first token `a`, at the offset read there, at the site `(ρc, 1)`, with the supports, directions and output
classes of the leaves and of the local composites and the labels of the word subdivisions read at the readings of the
context at the root token `pc` and the right lift `ρc` (`routeCoreBlocks_reached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken CompressedExpansion OExpr WordProgram Word DecoProgram eraseDecorated
  portWordAt liftBits finTypeBits routeKeyTP routeKeyTP_run routeLocKeyTP routeLocKeyTP_run)
open SymPlGH.Record.Direct.CompileProg (NB BB WInfo wIsB windowsOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits SubAt rootAt)

section Place

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {R₀ : RecordDatum L} {H : Type} [Group H]
  [Fintype H] [DecidableEq H] (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) {d : ℕ} (VC : WordClasses T M)
  {N q : ℕ} (Wk : CoreWalk RT R₀.signature H d (T.moveSel readers hreaders) (Fin N → Fin q))
  (Ev : CoreEval Wk M hsize Λ val)
  (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e → Prop)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → M.LMat)
  (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr R₀.signature u v) × List ℕ))
  (coordsK : List CToken × List (Word × Word) → List ℕ) (twistOf : ℕ → RT.Perms)
  (X' : CompressedExpansion R₀.signature) (ok : H → Fin M.blocks → Prop)
  (keys : List ((List CToken × List (Word × Word)) × ℕ)) (KLE : List (ℕ × Word × Word))
  (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (KW : ℕ)
  (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)
  {Ctx : Type} {eC : BitEncoding Ctx} {Kmax Omax : ℕ}
  (shP : Program (WEnvL Tb Gl R₀ H d × (ℕ × H)) (CoreShape Kmax Omax)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB (liftBits H))) (finTypeBits (CoreShape Kmax Omax)))
  {r : ℕ} {Ξ : Type} {eΞ : BitEncoding Ξ}
  (BaseP : Program Ctx ℕ eC NB) (rdsProgram : Program Ctx (List (ℕ × List (Fin r))) eC (readingsBits r))
  (readP : Program Ctx (List (ℕ × ℕ × Ξ)) eC (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB eΞ))))
  (lenP : Program Ctx ℕ eC NB)
  (dirP : Program Ctx (List (ℕ × ℕ × Fin M.blocks)) eC (listBitEncoding (dirDescBits M.blocks)))
  (startP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) ℕ (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB) NB)
  (inPtP outPtP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) H (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB)
    (liftBits H))
  (idIdxK wtIdxK : Program ((Ctx × WEnvL Tb Gl R₀ H d) × (((ℕ × ℕ × H × H) × (ℕ × H)) ×
      (Fin M.blocks × Fin VC.classes))) ℕ
    (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) (prodBitEncoding (siteCorBits H)
      (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding VC.classes)))) NB)



local notation "𝐑𝐊" => routeCoreEnvProgs T readers hreaders VC Ev.P Wk.code Wk.act code hrL X wt Cons prowL lift ty
  lmatL expK coordsK twistOf X' ok keys KLE Tb LB Gl KW uW shP BaseP rdsProgram readP lenP dirP startP inPtP outPtP idIdxK
  wtIdxK

variable (x : Ctx) (e : WEnvL Tb Gl R₀ H d) (off : ℕ) (ρ σ : H) (pc : ℕ) (ρc : H) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  {c : CExpr R₀.signature} {P₀ : DecoProgram} (htoks : e.1.1.1 = c.tokens)
  (hrecs : e.1.1.2 = EvenProg.recsOf code₀ (eraseDecorated P₀) [] c 0 0) (wp : CExpr R₀.signature → List ℕ)

variable (tagP offP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) ℕ
    (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB) NB)
  (islP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) Bool (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB) BB)
  (carries : Fin R₀.signature.coupons → Bool) (island : CExpr R₀.signature → Bool)
  (Ht : SegTokens tagP startP offP islP inPtP outPtP Wk.inProgram Wk.outP carries island (x, e) c 0 0)


variable (localL stripL leafL : ℕ → Bool) {A : Type} {eA : BitEncoding A}
  (toksP : Program (Ctx × WEnvL Tb Gl R₀ H d) (List A) (kEB eC (wenvLBits Tb LB Gl R₀ H d)) (listBitEncoding eA))
  (coreP islCP wordTP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) Bool
    (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB) BB) (ρ₀ σ₀ : H)
  (β₀P : Program (Ctx × WEnvL Tb Gl R₀ H d) ℕ (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB)

include htoks hrecs Ht

local notation "𝐋" => visitedCores Wk.inProgram Wk.outP carries island c ρ₀ σ₀
local notation "𝐖" => coreWidth M.blocks (coreDirN Ev.P) VC.classes
local notation "𝐄" => kEB eC (wenvLBits Tb LB Gl R₀ H d)
local notation "𝐂𝐓" => coreTokProgram 𝐄 eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀
local notation "𝐂𝐋" => coreLiftProgram 𝐄 eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀
local notation "𝐁𝐓" => tokOfBlockGP 𝐄 eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP M.blocks
  (coreDirN Ev.P) VC.classes β₀P
local notation "𝐎𝐓" => tokOfOffProgram 𝐄 eA toksP offP wordTP

end Place

end SymPlGH.Evaluation.Odd.Record
