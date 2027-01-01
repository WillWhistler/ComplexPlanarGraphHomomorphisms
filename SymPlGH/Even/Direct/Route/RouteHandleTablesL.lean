module

public import SymPlGH.Even.Direct.Route.RouteHandleKeys

/-!
# The gates, the identities and the next ports at the lifts as fixed finite tables

Lemma 14.37 (a letter has a finite table), at the lifts of the letters.

The strip program at lifted frames reads the gates of the letters, the identities of the selected letters and of the
ports, the next ports and the untyped selected letters by programs. Each is a fixed finite table: the gates and the
identities of the ports at the ports of at most `K` letters, none beyond (`gateTabPL`, `idLTabPL`), the identities of
the selected letters on their finitely many arguments (`idTabPL`), the capped next port (`nextCapL`, read by
`capPortTabProgram`), and the maps of the selected letters (`slotMapProgram`). The gates and the identities weigh at most the sums
and the largest weights of their tables (`plw_le_gateWBL`, `pew_le_idWBL`). With these tables the island equation of
the walk at the lifts at the keyed handle programs holds with no hypothesis on the programs of the strips
(`routeIslPL_walk_tables`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB lensOf WInfo wIsB windowsOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  colBits NoDupRef plBits pcolBits svColBits letterBits slotBits permsBits peBits qWords mem_qWords
  length_le_of_mem_qWords capPortTabProgram capPortTabProgram_run)

/-! ## The tables -/

section Tables

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Pt : ProbeTables M hsize Λ val)
  (LB : LedgerOps Λ) {R₀ : RecordDatum L} {H : Type} [Fintype H] [DecidableEq H]
  {readers : Fin R₀.letters → ℕ} (eS : BitEncoding (Σ b : Fin R₀.letters, Fin (readers b)))

local notation "FB" => finBitEncoding R₀.letters
local notation "fLB" => listBitEncoding (finBitEncoding R₀.letters)

variable (R₀ H) in
/-- The keys of the gates at the lifts at the ports of at most `K` letters. -/
def gateKeysL (K : ℕ) : List (Fin R₀.letters × List (Fin R₀.letters) × H × RT.Perms × H) :=
  (List.finRange R₀.letters).flatMap fun a => (qWords R₀ K).flatMap fun Q =>
    (Finset.univ : Finset H).toList.flatMap fun ρ => (Finset.univ : Finset RT.Perms).toList.flatMap fun h =>
      (Finset.univ : Finset H).toList.map fun s => (a, Q, ρ, h, s)

/-- **The gates at the lifts as a fixed finite table** at the ports of at most `K` letters, nothing elsewhere. -/
def gateTabPL (K : ℕ) (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry) :
    Program (Fin R₀.letters × List (Fin R₀.letters) × H × RT.Perms × H) Pt.LEntry
      (prodBitEncoding FB (prodBitEncoding fLB (prodBitEncoding (liftBits H) (prodBitEncoding permsBits
        (liftBits H))))) (plBits Pt LB) :=
  fixedFiniteValueTableProgram _ _ (gateKeysL R₀ H K) (fun k => gateEL k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2) none

omit [DecidableEq H] in
/-- A short gate key is a gate key. -/
theorem mem_gateKeysL {K : ℕ} (a : Fin R₀.letters) {Q : List (Fin R₀.letters)} (hQ : Q.length ≤ K) (ρ : H)
    (h : RT.Perms) (s : H) : (a, Q, ρ, h, s) ∈ gateKeysL (RT := RT) R₀ H K := by
  simp [gateKeysL, mem_qWords hQ]

omit [DecidableEq H] in
/-- Every gate key has a short word. -/
theorem length_le_of_mem_gateKeysL {K : ℕ} {k : Fin R₀.letters × List (Fin R₀.letters) × H × RT.Perms × H}
    (hk : k ∈ gateKeysL (RT := RT) R₀ H K) : k.2.1.length ≤ K := by
  simp only [gateKeysL, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hk
  obtain ⟨_, -, Q, hQ, _, _, _, rfl⟩ := hk
  exact length_le_of_mem_qWords hQ

/-- **The table of the gates at the lifts is exact** when there is no gate at the ports of more than `K` letters. -/
theorem gateTabPL_run {K : ℕ} {gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry}
    (hK : ∀ a Q ρ h s, K < Q.length → gateEL a Q ρ h s = none) (a : Fin R₀.letters) (Q : List (Fin R₀.letters))
    (ρ : H) (h : RT.Perms) (s : H) : (gateTabPL Pt LB K gateEL).run (a, Q, ρ, h, s) = gateEL a Q ρ h s := by
  by_cases hQ : Q.length ≤ K
  · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_gateKeysL a hQ ρ h s)
  · rw [gateTabPL, EvenProg.table_run_of_not_mem]
    · exact (hK a Q ρ h s (by omega)).symm
    · exact fun hm => hQ (length_le_of_mem_gateKeysL hm)

/-- A bound of the weights of the gates at the lifts: the sum of their weights over their keys. -/
def gateWBL (K : ℕ) (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry) : ℕ :=
  ((gateKeysL (RT := RT) R₀ H K).map fun k => Pt.plw LB.wt (gateEL k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2)).sum

omit [DecidableEq H] in
/-- **The gates at the lifts weigh at most `gateWBL`** when there is no gate at the ports of more than `K` letters. -/
theorem plw_le_gateWBL {K : ℕ} {gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry}
    (hK : ∀ a Q ρ h s, K < Q.length → gateEL a Q ρ h s = none) (a : Fin R₀.letters) (Q : List (Fin R₀.letters))
    (ρ : H) (h : RT.Perms) (s : H) : Pt.plw LB.wt (gateEL a Q ρ h s) ≤ gateWBL Pt LB K gateEL := by
  by_cases hQ : Q.length ≤ K
  · exact List.le_sum_of_mem (List.mem_map.mpr ⟨(a, Q, ρ, h, s), mem_gateKeysL a hQ ρ h s, rfl⟩)
  · rw [hK a Q ρ h s (by omega)]
    exact Nat.zero_le _

variable (R₀ H) in
/-- The keys of the identities of the ports at the lifts at the ports of at most `K` letters. -/
def idLKeysL (K : ℕ) : List (List (Fin R₀.letters) × H × RT.Perms × H) :=
  (qWords R₀ K).flatMap fun Q => (Finset.univ : Finset H).toList.flatMap fun ρ =>
    (Finset.univ : Finset RT.Perms).toList.flatMap fun h => (Finset.univ : Finset H).toList.map fun s => (Q, ρ, h, s)

/-- **The identities of the ports at the lifts as a fixed finite table** at the ports of at most `K` letters, nothing
elsewhere. -/
def idLTabPL (K : ℕ) (idLEL : List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry) :
    Program (List (Fin R₀.letters) × H × RT.Perms × H) Pt.LEntry
      (prodBitEncoding fLB (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))) (plBits Pt LB) :=
  fixedFiniteValueTableProgram _ _ (idLKeysL (RT := RT) R₀ H K) (fun k => idLEL k.1 k.2.1 k.2.2.1 k.2.2.2) none

/-- **The table of the identities of the ports at the lifts is exact** when there is no identity at the ports of more
than `K` letters. -/
theorem idLTabPL_run {K : ℕ} {idLEL : List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry}
    (hK : ∀ Q ρ h s, K < Q.length → idLEL Q ρ h s = none) (Q : List (Fin R₀.letters)) (ρ : H) (h : RT.Perms)
    (s : H) : (idLTabPL Pt LB K idLEL).run (Q, ρ, h, s) = idLEL Q ρ h s := by
  by_cases hQ : Q.length ≤ K
  · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (by simp [idLKeysL, mem_qWords hQ])
  · rw [idLTabPL, EvenProg.table_run_of_not_mem]
    · exact (hK Q ρ h s (by omega)).symm
    · intro hm
      simp only [idLKeysL, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hm
      obtain ⟨Q', hQ', _, _, _, he⟩ := hm
      obtain ⟨rfl, -⟩ := Prod.mk.inj he
      exact hQ (length_le_of_mem_qWords hQ')

/-- **The identities of the selected letters at the lifts as a table** on their finitely many arguments. -/
def idTabPL (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → RT.Perms → H → H → Fin M.blocks → Pt.Entry) :
    Program ((Σ b : Fin R₀.letters, Fin (readers b)) × RT.Perms × H × H × Fin M.blocks) Pt.Entry
      (prodBitEncoding eS (prodBitEncoding permsBits (prodBitEncoding (liftBits H) (prodBitEncoding (liftBits H)
        (finBitEncoding M.blocks))))) (peBits Pt LB) :=
  ofFiniteDomain _ _ fun x => idEL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

omit [DecidableEq H] in
/-- Running the program `idTabPL Pt LB eS idEL` on `(x, t, lam, ρ, c)` returns `idEL x t lam ρ c`. -/
@[simp] theorem idTabPL_run
    (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → RT.Perms → H → H → Fin M.blocks → Pt.Entry)
    (x : Σ b : Fin R₀.letters, Fin (readers b)) (t : RT.Perms) (lam ρ : H) (c : Fin M.blocks) :
    (idTabPL Pt LB eS idEL).run (x, t, lam, ρ, c) = idEL x t lam ρ c := rfl

/-- A bound of the weights of the identities of the selected letters at the lifts: the largest of their weights. -/
def idWBL (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → RT.Perms → H → H → Fin M.blocks → Pt.Entry) : ℕ :=
  Finset.univ.sup fun x : (Σ b : Fin R₀.letters, Fin (readers b)) × RT.Perms × H × H × Fin M.blocks =>
    Pt.pew LB.wt (idEL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)

omit [DecidableEq H] in
/-- **The identities of the selected letters at the lifts weigh at most `idWBL`.** -/
theorem pew_le_idWBL (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → RT.Perms → H → H → Fin M.blocks → Pt.Entry)
    (x : Σ b : Fin R₀.letters, Fin (readers b)) (t : RT.Perms) (lam ρ : H) (c : Fin M.blocks) :
    Pt.pew LB.wt (idEL x t lam ρ c) ≤ idWBL Pt LB idEL :=
  Finset.le_sup (f := fun x : (Σ b : Fin R₀.letters, Fin (readers b)) × RT.Perms × H × H × Fin M.blocks =>
    Pt.pew LB.wt (idEL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) (Finset.mem_univ (x, t, lam, ρ, c))

/-- **A map of the selected letters as a program**, on their finitely many values. -/
def slotMapProgram (g : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))) :
    Program (Σ a : Fin RT.letters, Fin (RT.readerCount a)) (Σ b : Fin R₀.letters, Fin (readers b)) slotBits eS :=
  ofFiniteDomain _ _ g

/-- Running the program `slotMapProgram eS g` on `x` returns `g x`. -/
@[simp] theorem slotMapProgram_run
    (g : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
    (x : Σ a : Fin RT.letters, Fin (RT.readerCount a)) : (slotMapProgram (RT := RT) eS g).run x = g x := rfl

/-- **The capped next port**: the next port at a port of at most `K` letters whose next port has at most `K` letters,
the port itself otherwise. -/
def nextCapL (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)) (K : ℕ)
    (a : Fin R₀.letters) (Q : List (Fin R₀.letters)) : List (Fin R₀.letters) :=
  if Q.length ≤ K ∧ (nextPort a Q).length ≤ K then nextPort a Q else Q

/-- The capped next ports of a short word stay short. -/
theorem nextCapL_length (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)) (K : ℕ)
    (a : Fin R₀.letters) (Q : List (Fin R₀.letters)) (hQ : Q.length ≤ K) : (nextCapL nextPort K a Q).length ≤ K := by
  unfold nextCapL
  split_ifs with h
  · exact h.2
  · exact hQ

/-- The capped next ports of a long word are the word. -/
theorem nextCapL_long (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)) (K : ℕ)
    (a : Fin R₀.letters) (Q : List (Fin R₀.letters)) (hQ : K < Q.length) : nextCapL nextPort K a Q = Q := by
  unfold nextCapL
  exact ite_eq_right (fun h => absurd h.1 (by omega))

/-- **On the ports of at most `K` letters kept by the next port, the capped next port is the next port.** -/
theorem nextCapL_of_le (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)) {K : ℕ}
    {a : Fin R₀.letters} {Q : List (Fin R₀.letters)} (hQ : Q.length ≤ K) (hn : (nextPort a Q).length ≤ K) :
    nextCapL nextPort K a Q = nextPort a Q := by
  unfold nextCapL
  exact ite_eq_left ⟨hQ, hn⟩

end Tables

/-! ## The island equation at the tables -/

section Route

local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (Cw ew : ℕ)
  (hr : ∀ a, RT.readerCount a ≤ d) (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ) (wp : CExpr R₀.signature → List ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → Prop)
  (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H → M.LMat)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (KLE : List (ℕ × Word × Word)) (KLF : List (List CToken × List (Word × Word))) (NV NW KT KO K : ℕ)
  (eS : BitEncoding (Σ b : Fin R₀.letters, Fin (readers b))) (far dualL : Fin R₀.letters → Fin R₀.letters)
  (letterP₀ : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  (wlP : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters)) (Kg : ℕ)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
  (sF sD : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
  (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry)
  (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → RT.Perms → H → H → Fin M.blocks → Pt.Entry)
  (idLEL : List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons
local notation "UW" => uWinLP Tb LB Gl R₀ H d routeDecProgram K
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KT K UW
local notation "STRP" => EvenProg.stripVPKL Tb LB Gl R₀ H d Pt K T un act eS lift far dualL letterP₀
  (EvenProg.capPortTabProgram K (nextCapL nextPort K)) wlP (slotMapProgram eS sF) (slotMapProgram eS sD) (gateTabPL Pt LB Kg gateEL)
  (idTabPL Pt LB eS idEL) (idLTabPL Pt LB Kg idLEL) (gateWBL Pt LB Kg gateEL) (idWBL Pt LB idEL) UW

end Route

/-! ## At the relifting algebra -/

section RouteR

local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (Cw ew : ℕ)
  (hr : ∀ a, RT.readerCount a ≤ d) (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ) (wp : CExpr R₀.signature → List ℕ)
  (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ) (P₁ : DecoProgram)
  (D₀ : DecoReading R₀) (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → Prop)
  (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H → M.LMat)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (KLE : List (ℕ × Word × Word)) (KLF : List (List CToken × List (Word × Word))) (NV NW KT KO K : ℕ)
  (eS : BitEncoding (Σ b : Fin R₀.letters, Fin (readers b))) (far dualL : Fin R₀.letters → Fin R₀.letters)
  (letterP₀ : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  (wlP : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters)) (Kg : ℕ)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
  (sF sD : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
  (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry)
  (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → RT.Perms → H → H → Fin M.blocks → Pt.Entry)
  (idLEL : List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry)

local notation "PT" => typedDecoProgram T X.letterOf tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD X.letterOf tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
local notation "UW" => uWinLP Tb LB Gl R₀ H d routeDecProgram K
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KT K UW
local notation "STRP" => EvenProg.stripVPKL Tb LB Gl R₀ H d Pt K T un act eS lift far dualL letterP₀
  (EvenProg.capPortTabProgram K (nextCapL nextPort K)) wlP (slotMapProgram eS sF) (slotMapProgram eS sD) (gateTabPL Pt LB Kg gateEL)
  (idTabPL Pt LB eS idEL) (idLTabPL Pt LB Kg idLEL) (gateWBL Pt LB Kg gateEL) (idWBL Pt LB idEL) UW

end RouteR

end SymPlGH.Record.Direct
