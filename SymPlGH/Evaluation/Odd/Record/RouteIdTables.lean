module

public import SymPlGH.Evaluation.Odd.Record.LiftedIdRows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenOccLifted

/-!
# The entries of the identities of letters and of the empty word as tables

Lemma 15.23 and Theorem 13.30 at the lifts of the letters (Lemmas 13.25 and 13.27).

The walk at the lifts reads the columns of the identities of the selected letters and of the empty word from two
programs (`letProgram`, `emptyP` of the walk). On their finitely many arguments they are tables (`letTabProgram`, `emptyTabProgram`),
whose columns weigh at most the largest of their weights (`letWB`, `emptyWB`). The entries of the identities
(`WordLines.idLetterE`, `WordLines.idEmptyE`) represent their rows where the rows of the identities are in the lines
of the tables and their scalars are values of the ledger (`idLetterE_rep_of_bank`, `idEmptyE_rep_of_bank`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace EvenProg

section Tables

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (liftBits finTypeBits)

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) {n : ℕ} (readers : Fin n → ℕ) (H : Type) [Fintype H]

/-- **The columns of the identities of the selected letters as a table** on their finitely many arguments. -/
def letTabProgram (letE : H → R.Perms → H → (Σ a : Fin n, Fin (readers a)) → Fin M.blocks → Tb.Entry) :
    Program ((H × R.Perms × H) × (Σ a : Fin n, Fin (readers a))) (Fin M.blocks → Tb.Entry)
      (prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))
        (idColLetterBits readers)) (colBits Tb LB) :=
  ofFiniteDomain _ _ fun x => letE x.1.1 x.1.2.1 x.1.2.2 x.2

/-- A bound of the weights of the columns of the identities of the selected letters: the largest of them. -/
def letWB (letE : H → R.Perms → H → (Σ a : Fin n, Fin (readers a)) → Fin M.blocks → Tb.Entry) : ℕ :=
  Finset.univ.sup fun x : (H × R.Perms × H) × (Σ a : Fin n, Fin (readers a)) =>
    cw Tb LB (letE x.1.1 x.1.2.1 x.1.2.2 x.2)

/-- **The columns of the identities of the selected letters weigh at most `letWB`.** -/
theorem cw_le_letWB (letE : H → R.Perms → H → (Σ a : Fin n, Fin (readers a)) → Fin M.blocks → Tb.Entry)
    (l : H) (h : R.Perms) (s : H) (x : Σ a : Fin n, Fin (readers a)) :
    cw Tb LB (letE l h s x) ≤ letWB Tb LB readers H letE :=
  Finset.le_sup (f := fun x : (H × R.Perms × H) × (Σ a : Fin n, Fin (readers a)) =>
    cw Tb LB (letE x.1.1 x.1.2.1 x.1.2.2 x.2)) (Finset.mem_univ ((l, h, s), x))

/-- **The columns of the identities of the empty word as a table** on their finitely many arguments. -/
def emptyTabProgram (emptyE : H → R.Perms → H → Fin M.blocks → Tb.Entry) :
    Program (H × R.Perms × H) (Fin M.blocks → Tb.Entry)
      (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) (colBits Tb LB) :=
  ofFiniteDomain _ _ fun x => emptyE x.1 x.2.1 x.2.2
/-- Running the empty table program reads the empty entry. -/
theorem emptyTabP_run (emptyE : H → R.Perms → H → Fin M.blocks → Tb.Entry) (ρ : H) (h : R.Perms) (s : H) :
    (emptyTabProgram Tb LB H emptyE).run (ρ, h, s) = emptyE ρ h s := rfl


/-- A bound of the weights of the columns of the identities of the empty word: the largest of them. -/
def emptyWB (emptyE : H → R.Perms → H → Fin M.blocks → Tb.Entry) : ℕ :=
  Finset.univ.sup fun x : H × R.Perms × H => cw Tb LB (emptyE x.1 x.2.1 x.2.2)

/-- **The columns of the identities of the empty word weigh at most `emptyWB`.** -/
theorem cw_le_emptyWB (emptyE : H → R.Perms → H → Fin M.blocks → Tb.Entry) (ρ : H) (h : R.Perms) (s : H) :
    cw Tb LB (emptyE ρ h s) ≤ emptyWB Tb LB H emptyE :=
  Finset.le_sup (f := fun x : H × R.Perms × H => cw Tb LB (emptyE x.1 x.2.1 x.2.2)) (Finset.mem_univ (ρ, h, s))

end Tables

end EvenProg

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (S : CouponSignature n)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {act : H → R.Perms → R.Perms}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)

/-- **The entry of the identity of a letter of line letters represents its row** (Theorem 13.30 at lifts), where the
banks of the stored lists lie in the row bank of the representatives of the tables (`inLines_idRowL`) and the scalars
of the rows of the identities are values of the ledger (`exists_represents_of_inLines`). -/
theorem idLetterE_rep_of_bank (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (hrep : ∀ (g₁ : R.Perms) (t₁ : H) (g₂ : R.Perms) (t₂ : H) (x₀ z₀ x z : M.UnitIdx) (μ : L.K),
      InRowBank Tb.rep (μ • M.fullBankVecM (storedList R A g₁ t₁) (storedList R A g₂ t₂) x₀ z₀ x z))
    (hval : ∀ (l : H) (h : R.Perms) (s : H) (x : Σ a : Fin n, Fin (readers a)) (c₁ : Fin M.blocks) (c : L.K)
      (r : Fin Tb.n), c ≠ 0 → W.idRowL T readers hreaders S mat A hsize l h s [x] c₁ = c • Tb.rep r →
        ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c)
    (l : H) (h : R.Perms) (s : H) (x : Σ a : Fin n, Fin (readers a)) (c : Fin M.blocks)
    (hx : ∀ l' : H, M.isLine (T.lo l' x.1)) :
    Tb.Represents (W.idLetterE T readers hreaders S mat A Tb l h s x c)
      (W.idRowL T readers hreaders S mat A hsize l h s [x] c) :=
  W.idLetterE_rep T readers hreaders mat A Tb (EvenProg.exists_represents_of_inLines Tb
    (W.inLines_idRowL T readers hreaders mat A hA hT hR Tb.rep hrep l h s [x]
      (fun a ha l' => by
        simp only [TSel.letters, List.map_cons, List.map_nil, List.mem_singleton] at ha
        rw [ha]
        exact hx l') c)
    (fun c' r hc hcr => hval l h s x c c' r hc hcr))

/-- **The entry of the identity of the empty word represents its row** (Theorem 13.30 at lifts), under the same facts
of the tables at the empty word. -/
theorem idEmptyE_rep_of_bank (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (hrep : ∀ (g₁ : R.Perms) (t₁ : H) (g₂ : R.Perms) (t₂ : H) (x₀ z₀ x z : M.UnitIdx) (μ : L.K),
      InRowBank Tb.rep (μ • M.fullBankVecM (storedList R A g₁ t₁) (storedList R A g₂ t₂) x₀ z₀ x z))
    (hval : ∀ (l : H) (h : R.Perms) (s : H) (c₁ : Fin M.blocks) (c : L.K) (r : Fin Tb.n),
      c ≠ 0 → W.idRowL T readers hreaders S mat A hsize l h s [] c₁ = c • Tb.rep r →
        ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c)
    (ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) :
    Tb.Represents (W.idEmptyE T readers hreaders S mat A Tb ρ h s c)
      (W.idRowL T readers hreaders S mat A hsize ρ h s [] c) :=
  W.idEmptyE_rep T readers hreaders mat A Tb (EvenProg.exists_represents_of_inLines Tb
    (W.inLines_idRowL T readers hreaders mat A hA hT hR Tb.rep hrep ρ h s [] (fun a ha => by
      simp only [TSel.letters, List.map_nil, List.not_mem_nil] at ha) c)
    (fun c' r hc hcr => hval ρ h s c c' r hc hcr))

end WordLines

end SymPlGH.Evaluation.Odd.Record
