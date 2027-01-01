module

public import SymPlGH.Evaluation.Odd.Record.Row.RowSupportFold
public import SymPlGH.Even.Direct.Compile.CompileProgramPieceStep
public import SymPlGH.Even.Direct.TD.TDWalkLeaves

/-!
# The blocks of the leaves by their kinds

Lemma 14.36 (the leaves of the fold: the fixed local maps, the word nodes and the
island cores), with the quotient lemma of Section 12.

The block of a leaf of the walk is the block of its kind (`leafBlk`): an identity, a read cup, a read cap, a table
entry, an island core, and the leaves of kind F otherwise. A fact of the blocks of the kinds at the leaves of these
kinds is a fact of the block of every leaf (`leafBlk_cases`); its length and its unions are those of the blocks of the
kinds (`length_leafBlk`, `leafBlk_unions`). Its program selects the program of the kind by the tag of the root token of
the leaf and the island test (`leafBlkP`, `leafBlkProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run eqP eqP_run)
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits)
open EvenProg (rootTag)
open SymPlGH.Record.Direct (IsReaderBlock)

section Dispatch

variable {n : ℕ} {S : CouponSignature n} {H : Type} {Context : Type} {r : ℕ} (island : CExpr S → Bool)
  (bF bI bU bA bT bC : Context → CExpr S → ℕ → ℕ → H → H → FoldDefs r)

/-- **The block of a leaf by its kind** (Lemma 14.36): the block of an identity, of a read cup, of a read cap, of a
table entry, of an island core, and the block of kind F at the other leaves. -/
def leafBlk (x : Context) (c : CExpr S) (t off : ℕ) (ρ σ : H) : FoldDefs r :=
  match c with
  | .identity _ => bI x c t off ρ σ
  | .cup _ => bU x c t off ρ σ
  | .cap _ => bA x c t off ρ σ
  | .table _ _ _ => bT x c t off ρ σ
  | .comp f g => if island (.comp f g) then bC x c t off ρ σ else bF x c t off ρ σ
  | _ => bF x c t off ρ σ

variable {island bF bI bU bA bT bC}

/-- **A fact of the blocks of the kinds at the leaves of these kinds holds at the block of a leaf** (Lemma 14.36): a
leaf read by a handle is an identity, a read cup, a read cap, a table entry, an island core, an occurrence or a block
read by the programs of the readers. -/
theorem leafBlk_cases {carries : Fin S.coupons → Bool} {P : FoldDefs r → Prop} (x : Context) (c : CExpr S)
    (t off : ℕ) (ρ σ : H) (hc : IsEvalLeaf carries island c)
    (hF : (∃ k, c = .occ k) ∨ IsReaderBlock carries island c → P (bF x c t off ρ σ))
    (hI : (∃ w, c = .identity w) → P (bI x c t off ρ σ)) (hU : (∃ w, c = .cup w) → P (bU x c t off ρ σ))
    (hA : (∃ w, c = .cap w) → P (bA x c t off ρ σ)) (hT : (∃ l s u, c = .table l s u) → P (bT x c t off ρ σ))
    (hC : (∃ f g, c = .comp f g ∧ island (.comp f g) = true) → P (bC x c t off ρ σ)) :
    P (leafBlk island bF bI bU bA bT bC x c t off ρ σ) := by
  cases c with
  | identity w => exact hI ⟨w, rfl⟩
  | cup w => exact hU ⟨w, rfl⟩
  | cap w => exact hA ⟨w, rfl⟩
  | table l s u => exact hT ⟨l, s, u, rfl⟩
  | comp f g =>
      dsimp only [leafBlk]
      split
      · rename_i hi
        exact hC ⟨f, g, rfl, hi⟩
      · rename_i hi
        refine hF (Or.inr ⟨by simpa using hi, ?_⟩)
        have h : (island (.comp f g) || occReadNode carries f g) = true := hc
        simpa [hi] using h
  | occ k => exact hF (Or.inl ⟨k, rfl⟩)
  | read _ => exact hF (Or.inr trivial)
  | select _ => exact hF (Or.inr trivial)
  | tensor _ _ => exact hc.elim

/-- The blocks of the kinds have one length, so has the block of a leaf. -/
theorem length_leafBlk {w : ℕ} (hF : ∀ x c t off ρ σ, (bF x c t off ρ σ).length = w)
    (hI : ∀ x c t off ρ σ, (bI x c t off ρ σ).length = w) (hU : ∀ x c t off ρ σ, (bU x c t off ρ σ).length = w)
    (hA : ∀ x c t off ρ σ, (bA x c t off ρ σ).length = w) (hT : ∀ x c t off ρ σ, (bT x c t off ρ σ).length = w)
    (hC : ∀ x c t off ρ σ, (bC x c t off ρ σ).length = w) (x : Context) (c : CExpr S) (t off : ℕ) (ρ σ : H) :
    (leafBlk island bF bI bU bA bT bC x c t off ρ σ).length = w := by
  cases c with
  | identity _ => exact hI _ _ _ _ _ _
  | cup _ => exact hU _ _ _ _ _ _
  | cap _ => exact hA _ _ _ _ _ _
  | table _ _ _ => exact hT _ _ _ _ _ _
  | comp f g =>
      dsimp only [leafBlk]
      split
      · exact hC _ _ _ _ _ _
      · exact hF _ _ _ _ _ _
  | occ _ => exact hF _ _ _ _ _ _
  | read _ => exact hF _ _ _ _ _ _
  | select _ => exact hF _ _ _ _ _ _
  | tensor _ _ => exact hF _ _ _ _ _ _

/-- The blocks of the kinds are unions, so is the block of a leaf. -/
theorem leafBlk_unions (hF : ∀ x c t off ρ σ, ∀ df ∈ bF x c t off ρ σ, df.2 = none)
    (hI : ∀ x c t off ρ σ, ∀ df ∈ bI x c t off ρ σ, df.2 = none)
    (hU : ∀ x c t off ρ σ, ∀ df ∈ bU x c t off ρ σ, df.2 = none)
    (hA : ∀ x c t off ρ σ, ∀ df ∈ bA x c t off ρ σ, df.2 = none)
    (hT : ∀ x c t off ρ σ, ∀ df ∈ bT x c t off ρ σ, df.2 = none)
    (hC : ∀ x c t off ρ σ, ∀ df ∈ bC x c t off ρ σ, df.2 = none) (x : Context) (c : CExpr S) (t off : ℕ)
    (ρ σ : H) : ∀ df ∈ leafBlk island bF bI bU bA bT bC x c t off ρ σ, df.2 = none := by
  cases c with
  | identity _ => exact hI _ _ _ _ _ _
  | cup _ => exact hU _ _ _ _ _ _
  | cap _ => exact hA _ _ _ _ _ _
  | table _ _ _ => exact hT _ _ _ _ _ _
  | comp f g =>
      dsimp only [leafBlk]
      split
      · exact hC _ _ _ _ _ _
      · exact hF _ _ _ _ _ _
  | occ _ => exact hF _ _ _ _ _ _
  | read _ => exact hF _ _ _ _ _ _
  | select _ => exact hF _ _ _ _ _ _
  | tensor _ _ => exact hF _ _ _ _ _ _

end Dispatch

section Program

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Fintype H] {r : ℕ} {E : Type} {eE : BitEncoding E}

/-- The bits of the input of a leaf block: an environment and a site. -/
local notation "IB" => prodBitEncoding eE (EvenProg.siteDBits H)

/-- **The program of the block of a leaf** (Lemma 14.36): the program of the kind selected by the tag of the root
token of the leaf (`rootTag`: `3` an identity, `4` a read cup, `5` a read cap, `2` a table entry, `8` a composite) and,
at a composite, the island test. -/
def leafBlkP (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
    (pF pI pU pA pT pC : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r) IB (foldDefsBits r)) :
    Program (E × (ℕ × ℕ × H × H)) (FoldDefs r) IB (foldDefsBits r) :=
  let site : Program (E × (ℕ × ℕ × H × H)) (E × ℕ) IB (prodBitEncoding eE NB) :=
    (projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _))
  let tag : Program (E × (ℕ × ℕ × H × H)) ℕ IB NB := tagP.comp site
  let isTag (k : ℕ) : Program (E × (ℕ × ℕ × H × H)) Bool IB BB := eqP tag (constant _ NB k)
  ifProgram (isTag 3) pI (ifProgram (isTag 4) pU (ifProgram (isTag 5) pA (ifProgram (isTag 2) pT
    (ifProgram (isTag 8) (ifProgram (islP.comp site) pC pF) pF))))

/-- **The program of the block of a leaf runs the program of its kind**, when the tag of the root token of the leaf
is its tag, the island test there is that of the leaf at a composite, and the programs of the kinds run the blocks of
the kinds at the leaves of these kinds. -/
theorem leafBlkProgram_run {Context : Type} (island : CExpr S → Bool)
    (bF bI bU bA bT bC : Context → CExpr S → ℕ → ℕ → H → H → FoldDefs r)
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
    (pF pI pU pA pT pC : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r) IB (foldDefsBits r)) (x : Context) (e : E)
    (c : CExpr S) (t off : ℕ) (ρ σ : H) (htag : tagP.run (e, t) = rootTag c)
    (hisl : ∀ f g, c = .comp f g → islP.run (e, t) = island (.comp f g))
    (hF : pF.run (e, (t, off, ρ, σ)) = bF x c t off ρ σ) (hI : pI.run (e, (t, off, ρ, σ)) = bI x c t off ρ σ)
    (hU : pU.run (e, (t, off, ρ, σ)) = bU x c t off ρ σ) (hA : pA.run (e, (t, off, ρ, σ)) = bA x c t off ρ σ)
    (hT : pT.run (e, (t, off, ρ, σ)) = bT x c t off ρ σ) (hC : pC.run (e, (t, off, ρ, σ)) = bC x c t off ρ σ) :
    (leafBlkP tagP islP pF pI pU pA pT pC).run (e, (t, off, ρ, σ)) =
      leafBlk island bF bI bU bA bT bC x c t off ρ σ := by
  simp only [leafBlkP, ifProgram_run, eqP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, htag]
  cases c with
  | identity _ => simpa [rootTag, leafBlk] using hI
  | cup _ => simpa [rootTag, leafBlk] using hU
  | cap _ => simpa [rootTag, leafBlk] using hA
  | table _ _ _ => simpa [rootTag, leafBlk] using hT
  | comp f g =>
      have hi := hisl f g rfl
      simp only [rootTag, leafBlk, hi]
      split <;> simp_all
  | occ _ => simpa [rootTag, leafBlk] using hF
  | read _ => simpa [rootTag, leafBlk] using hF
  | select ls => cases ls <;> simpa [rootTag, leafBlk] using hF
  | tensor _ _ => simpa [rootTag, leafBlk] using hF

end Program

end SymPlGH.Evaluation.Odd.Record
