module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootFit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoStrips
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoKinds

/-!
# The oracle of the evaluation expression fits it at the root (Section 14.10, Step
'decorations')

At the oracle table of the evaluation expression (`privTurns`) over its decorated program, the oracle of the base of
the route fits the expression under the strip pair and the reading by reference at the strips
(`privRoot_hfit_privTurns`, the field `hfit` of the root data), and the oracle is reached at every tuple of the domain
(`privRoot_kinds_privTurns`, the hypothesis of the field `hdef`): the letters of the oracle table fit the turn
coordinates (`hlet_privTurns`), its table values off the strips refer to one letter (`hone_privTurns`), its kinds fit
(`kindsFitC_privTurns`), and its strips hold the strip values of the nodes of their words (`hst_privTurns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (trL : ℕ) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ) (tl : Letter → G → Letter) (loT : Letter → Fin RT.letters)
  (val : ℕ → RT.Perms) (Pd : DecoProgram) (lab : NodeLab (C.datum f conj)) (c : CExpr (C.datum f conj).signature)
  (Q : DecoProgram)

local notation "𝒳" => C.routeExpansion f conj rail table

local notation "𝒸" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

local notation "𝒶" => letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

local notation "𝐏₀" => Pd ++ wordExtras ws lab c ++ Q

local notation "𝐰" => eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)

local notation "𝐭𝐮" => privTurns ws rail trL slL dlL cb Pd.length c

include val in
/-- **The kinds of the oracle table of the evaluation expression fit** (`kindsFitC_privTurns` at the expansion of the
route with a table and a rail): the hypothesis of the reached oracle at the root. -/
theorem privRoot_kinds_privTurns
    (hmate : ∀ y, TL.σ ((𝒳).letterOf (dualLetter y)) = (TL.σ ((𝒳).letterOf y))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((𝒳).letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l ((𝒳).letterOf x))
    (htabL : ∀ l u v e, table l u v = some e →
      (dlL l = false → ReadsInRunAt TL e) ∧ (dlL l = true → ∃ Z, LeafReads TL (𝒳).letterOf e Z))
    (hleafS : ∀ l, dlL l = true → slL l = false)
    (hPd : eraseDecorated Pd = ws) (hports : c.PortsBelow ws.length)
    (htab : ∀ l s t, ∀ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars 𝒳 ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = islReads trL slL dlL (𝒳).letterOf l (portWordAt ws t))
    (hlp : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ trL →
      IslNodes ws slL dlL cb (𝐏₀) e.1 l t)
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars 𝒳 (𝐰) c = some (E, ps)) :
    KindsFitC TL 𝒳 (𝐰) (turnCoords 𝒳 𝒸 (𝐰)) tl loT hreaders₀ (𝐭𝐮) (𝐏₀) 1 c 0 :=
  kindsFitC_privTurns TL 𝒳 (letterCup := 𝒸) (letterCap := 𝒶) ws rail trL slL dlL cb tl loT hreaders₀ val hmate hdual
    hlo (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) (fun _ => rfl) (fun a => readSlots_letterCapOf _ _ a)
    (fun w => by
      rw [List.map_append, wordPerm_append, wordPerm_dualWord (T := TL) (lo := (𝒳).letterOf) hmate w, mul_inv_cancel])
    htabL hleafS Pd lab c Q hPd hports htab hlp hE

/-- **The oracle of the base fits the evaluation expression under the strip pair and the reading by reference at the
strips** (the field `hfit` of the root data of an entry), at the oracle table of the
evaluation expression over its decorated program. -/
theorem privRoot_hfit_privTurns
    (hmate : ∀ y, TL.σ ((𝒳).letterOf (dualLetter y)) = (TL.σ ((𝒳).letterOf y))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((𝒳).letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l ((𝒳).letterOf x))
    (htabL : ∀ l u v e, table l u v = some e →
      (dlL l = false → ReadsInRunAt TL e) ∧ (dlL l = true → ∃ Z, LeafReads TL (𝒳).letterOf e Z))
    (hleafS : ∀ l, dlL l = true → slL l = false)
    (hPd : eraseDecorated Pd = ws) (hports : c.PortsBelow ws.length)
    (htab : ∀ l s t, ∀ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars 𝒳 ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = islReads trL slL dlL (𝒳).letterOf l (portWordAt ws t))
    (hlp : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ trL →
      IslNodes ws slL dlL cb (𝐏₀) e.1 l t)
    (htr : ∀ l, slL l = true → l ≠ trL)
    {α : Type} (wl : Letter → α) (fw : Letter → α) (hwl : ∀ y l, wl (tl y l) = fw y)
    (stripOf : ℕ → Word → Word → Option (List α))
    (hso : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → slL l = true →
      stripOf l (portWordAt ws s) (portWordAt ws t) = some ((stripWord (portWordAt ws t)).map fw) ∧
        (portWordAt ws t).length = 2 * (stripWord (portWordAt ws t)).length + (portWordAt ws s).length)
    (D : DecoReading RT) (hD : DualStarts D)
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars 𝒳 (𝐰) c = some (E, ps)) :
    OracleFits (turnCoords 𝒳 𝒸 (𝐰)) (decoAlg (typedDecoProgram TL (𝒳).letterOf tl (𝐏₀)) D)
      (routeOracleExt C f conj rail table TL hreaders₀ (𝐰) (𝐏₀) (𝐭𝐮) val dlL c)
      (fun g σ => StripPairW (𝐰) slL g (DecoSel.den (typedDecoProgram TL (𝒳).letterOf tl (𝐏₀)) D σ) ∧
        StripRefAt (𝐰) (typedDecoProgram TL (𝒳).letterOf tl (𝐏₀)) wl slL stripOf g σ) c 0 :=
  oracleFits_routeOracleExt_strips C f conj rail table TL hreaders₀ (𝐰) (𝐏₀) (𝐭𝐮) val dlL c tl loT slL hleafS hmate
    hdual htabL hE
    (hlet_privTurns rail trL slL dlL cb 𝒳 TL (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) (fun _ => rfl)
      (fun a => readSlots_letterCapOf _ _ a) Pd lab c Q hPd hports htab hlp 1)
    (hone_privTurns ws rail trL slL dlL cb TL 𝒳 (𝐰) Pd lab c Q hlp 1)
    (privRoot_kinds_privTurns C f conj rail table TL hreaders₀ ws trL slL dlL cb tl loT val Pd lab c Q hmate hdual hlo
      htabL hleafS hPd hports htab hlp hE)
    wl fw hwl stripOf
    (hst_privTurns TL 𝒳 ws rail trL slL dlL cb Pd lab c Q hPd hports fw stripOf htr hlp hso 1) D hD

end SymPlGH.Paper.Section14Record
