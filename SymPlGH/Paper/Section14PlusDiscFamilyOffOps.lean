module

public import SymPlGH.Paper.Section14PlusDiscFamilyOffAtomP
public import SymPlGH.Paper.Section14PlusDiscFamilyOffFrame
public import SymPlGH.Paper.Section14PlusDiscCOffToks
public import SymPlGH.Paper.Section14RecordPlusClose

/-! The symbolic disc prints all coordinate operations, without a separate bit stream. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CoreProg (wordLens)

variable {P : PlusData}

def coSId (lens : List ℕ) (u : List SItem) : ℕ := coIdAr (wlenL lens u)

def coSCup (lens : List ℕ) (u : List SItem) : ℕ := coCupAr (wlenL lens u)

/-- The operations to emit at a token. An expression at a pairing marks a closing. -/
def coSOp (lens : List ℕ) (t : DTok P) : List COffOp :=
  coTokOps (coSId lens) (coSId lens) (coSCup lens) (fun op _ => coAtomAr lens op) (t, false)

def coSOps (lens : List ℕ) (ts : List (DTok P)) : List COffOp :=
  ts.reverse.flatMap (coSOp lens)

theorem coSOps_bits (lens : List ℕ) (ts : List (DTok P)) (bs : List Bool) (h : ts.length = bs.length) :
    coSOps lens ts = coOpsOf (coSId lens) (coSId lens) (coSCup lens) (fun op _ => coAtomAr lens op) ts bs := by
  induction ts generalizing bs with
  | nil => rfl
  | cons t ts ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      rw [coOpsOf_cons, ← ih bs (Nat.succ.inj h)]
      simp only [coSOps, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rfl

variable {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐋" => wordLens (Cat.plusProgram ws)
local notation "𝐊" => plusKinds Cat ws
local notation "𝐚" => coPieceEcAr Cat ws
local notation "𝐩" => Section14Composite.Piece P

theorem coWLenL (Cat : PlusCatalogue P) (ws : WordProgram) (u : List SItem) :
    wlenL (𝐋) u = (spellW Cat ws u).length := (sWLen_eq (Cat := Cat) ws u).symm

theorem co_listed (h : Cat.WordsListed ws) (u : List SItem) : Cat.Listed (spellW Cat ws u) := by
  intro a ha
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp ha
  exact PlusCatalogue.portWordAt_listed h p a hp

theorem coSCup_spells (h : Cat.WordsListed ws) (u : List SItem) :
    coSCup (𝐋) u = (𝐚) ((𝐊).cup (spellW Cat ws u)) := by
  rw [coSCup, coWLenL]
  exact (coAr_bend Cat ws _ (co_listed h u)).symm

/-- Stored expressions are evaluated on their compressed tokens. For the two
omitted types of piece the arity is determined by a spelled length. -/
theorem coAtomAr_spells (h : Cat.WordsListed ws) (sp : SPiece P) (a : 𝐩) (ha : PieceRep Cat ws sp a) :
    coAtomAr (𝐋) (some sp) = (𝐚) a := by
  obtain ⟨hk, hs, ht, hsome, homit⟩ := ha
  rcases he : sp.expr with _ | e
  · simp only [coAtomAr, he, hk, coWLenL, hs, ht]
    cases homit he with
    | bend v =>
      have hlen : ((𝐊).cup (spellW Cat ws v)).tgt.length / 2 = (spellW Cat ws v).length := by
        simp [plusKinds, WordNode.dualWord]; omega
      rw [hlen]
      change coCupAr _ = _
      exact (coAr_bend Cat ws _ (co_listed h v)).symm
    | rotate v =>
      have hlen : (WordNode.dualWord (spellW Cat ws v) ++ spellW Cat ws v).length / 2 =
          (spellW Cat ws v).length := by simp [WordNode.dualWord]; omega
      simp only [ite_true, hlen]
      exact (coAr_rotPair Cat ws _ (co_listed h v)).symm
  · simp only [coAtomAr, he, hsome e he, coPieceEcAr]

theorem coSOps_disc (h : Cat.WordsListed ws) (d : SDisc P) (Δ : Disc Letter 𝐩) (hr : DRel Cat ws d Δ) :
    coSOps (𝐋) (Disc.stoks Cat ws d) = coDOps (𝐊) (𝐚) coIdentEcAr Δ := by
  have hi (u : List SItem) : coSId (𝐋) u = coIdentEcAr (spellW Cat ws u) := by
    rw [coSId, coWLenL]; rfl
  have hd (u : List SItem) : coSId (𝐋) u = coIdentEcAr (dualStr (𝐊) (spellW Cat ws u)) := by
    rw [hi, coIdentEcAr, coIdentEcAr, sdisc_length_dualStr]
  obtain ⟨hl, he⟩ := coOpsOf_disc Cat ws (coSId (𝐋)) (coSId (𝐋)) (coSCup (𝐋))
    (fun op _ => coAtomAr (𝐋) op) (𝐚) coIdentEcAr (fun _ => false)
    (RA := PieceRep Cat ws) (RL := LocalRep Cat ws) (coAtomAr_spells h)
    (fun sp a ha => coAtomAr_spells h sp a ha.1) hi hd (coSCup_spells h) d Δ hr
  exact (coSOps_bits _ _ _ hl).trans he

theorem coSOps_look {X : CompressedExpansion P.R.signature}
    (hw : EcLeafW (coLW (𝐋)) X (Cat.plusProgram ws))
    (h : Cat.WordsListed ws) (d : SDisc P) (Δ : Disc Letter 𝐩) (hr : DRel Cat ws d Δ)
    {E : Σ u v, Expr P.R.signature u v} {ps : List ℕ}
    (he : CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (𝐊))) = some (E, ps))
    (p : List Step) :
    coLook p (((coSOps (𝐋) (Disc.stoks Cat ws d)).foldl coStep []).headD coNil) =
      ((Δ.term (𝐊)).sub p).map fun _ => (offAt E.2.2 p, subArity E.2.2 p) := by
  rw [coSOps_disc h d Δ hr]
  exact coLook_disc_ecAr hw Δ he p

end SymPlGH.Paper.Section14Record
