module

public import SymPlGH.Paper.Section14PlusWrapOwnBoth
public import SymPlGH.Paper.Section14PlusCrossOwnChild
public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeFirst
public import SymPlGH.Paper.Section14PlusDiscEntLoc
public import SymPlGH.Paper.Section14PlusDiscNodeTyping

/-! # Lifts of the crossing entries of two juxtaposed expressions -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {F : ℕ → ℕ → H → Prop} {l : H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat r.program a))


/-- Count and coverage together locate the body entry. The local disc
    with that body has precisely one extra path, the empty path. -/
private theorem entry_mem_body {W A κ : Type} {b : Body W A} {es : List (List Step × List W × κ)}
    (hc : FamCovered b.family es) (hs : FamSized b.family es) {e} (he : e ∈ es) :
    ∃ d, (d,e.1) ∈ b.family := by
  let keep : Disc W A × List Step → Bool := fun e => e.1.str.isSome
  have hn := nodup_discPrunedFamily (fun _ => false) (Disc.local [] none b)
  rw [discPrunedFamily_nopr, Disc.family, List.map_cons] at hn
  have hb := (List.nodup_cons.mp hn).2
  have hk : ((b.family.filter keep).map Prod.snd).Nodup :=
    hb.sublist ((List.filter_sublist (p := keep)).map _)
  have hsub : (b.family.filter keep).map Prod.snd ⊆ es.map Prod.fst := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hz,hh⟩ := List.mem_filter.mp hz
    obtain ⟨S,hS⟩ := Option.isSome_iff_exists.mp hh
    obtain ⟨k,hk⟩ := hc z hz S hS
    exact List.mem_map.mpr ⟨(z.2, S, k), hk, rfl⟩
  have hlen : (b.family.filter keep).length = es.length := by
    rw [← List.countP_eq_length_filter]
    exact hs
  have hperm := (List.subperm_of_subset hk hsub).perm_of_length_le
    (by rw [List.length_map, List.length_map, hlen])
  obtain ⟨⟨d,p⟩,hd,hp⟩ := List.mem_map.mp (hperm.mem_iff.mpr (List.mem_map.mpr ⟨e,he,rfl⟩))
  change p = e.1 at hp
  subst p
  exact ⟨d,(List.mem_filter.mp hd).1⟩

private theorem crossEntry_append_lift {W A : Type} {K₀ : Kinds W A} {out : Term W A → H}
    (hid : out (.ident []) = 1) (hmul : ∀ f g, out (.tensor f g) = out g * out f)
    (b B : Body W A) (d : Disc W A) (p : List Step) (l : H) (h : (d,p) ∈ b.family) :
    tLift out ((b.append B).term K₀) p l = tLift out (b.term K₀) p (permLift (out (B.term K₀)) l) := by
  cases b with
  | nil => simp [Body.family] at h
  | disc a r =>
    rw [Body.family] at h
    rcases List.mem_append.mp h with ha | hr
    · obtain ⟨⟨d',q⟩,_,he⟩ := List.mem_map.mp ha
      cases he
      simp only [Body.append, Body.term, tLift]
      rw [out_append hid hmul r B]
      simp [permLift, mul_inv_rev, mul_assoc]
    · obtain ⟨⟨d',q⟩,hq,he⟩ := List.mem_map.mp hr
      cases he
      simp only [Body.append, Body.term, tLift]
      exact crossEntry_append_lift hid hmul r B _ q l hq
  | leg w r =>
    rw [Body.family] at h
    obtain ⟨⟨d',q⟩,hq,he⟩ := List.mem_map.mp h
    cases he
    simp only [Body.append, Body.term, tLift]
    exact crossEntry_append_lift hid hmul r B _ q l hq

/-- In a pair of discs, only the first disc sees the permutation of its neighbour. -/
theorem Record.CrossEntryLift.pair {da db : Disc Letter 𝐀} {ca cb : List GeomEntry}
    (ha : Record.CrossEntryLift Cat K r T (da.term 𝐊) ca (permLift (𝐨 (db.term 𝐊)) l))
    (hb : Record.CrossEntryLift Cat K r T (db.term 𝐊) cb l) :
    Record.CrossEntryLift Cat K r T
      ((Disc.local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil))).term 𝐊)
      (prefE [Step.tens_l] ca ++ prefE [Step.tens_r, Step.tens_l] cb) l := by
  have he : 𝐨 (.ident []) = 1 := (ins_id_empty Cat r.program T).2
  have ho : 𝐨 (.tensor (db.term 𝐊) (.ident [])) = 𝐨 (db.term 𝐊) := by
    rw [show 𝐨 (.tensor (db.term 𝐊) (.ident [])) = 𝐨 (.ident []) * 𝐨 (db.term 𝐊) from outPC_tensor _ _,
      he, one_mul]
  intro c hc hne
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
    simp only [Disc.term, Body.term, List.cons_append, List.nil_append, tLift, ho]
    exact ha u hu hne
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
    simp only [Disc.term, Body.term, List.cons_append, List.nil_append, tLift, he, permLift, inv_one, one_mul]
    exact hb u hu hne

/-- The cups in the first body retain their paths and see the new suffix. The
second body's paths are prefixed by one right step for each item of the first. -/
theorem Record.CrossEntryLift.append {ba bb : Body Letter 𝐀} {ca cb : List GeomEntry}
    (hcs : ∀ c ∈ ca, ∃ d, (d,c.1) ∈ ba.family)
    (ha : Record.CrossEntryLift Cat K r T (ba.term 𝐊) ca (permLift (𝐨 (bb.term 𝐊)) l))
    (hb : Record.CrossEntryLift Cat K r T (bb.term 𝐊) cb l) :
    Record.CrossEntryLift Cat K r T ((ba.append bb).term 𝐊)
      (ca ++ prefE (tensRs ba.items.length) cb) l := by
  intro c hc hne
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨S,hS⟩ := hcs c hc
    rw [crossEntry_append_lift (out := 𝐨) (K₀ := 𝐊) (ins_id_empty Cat r.program T).2 (fun _ _ => outPC_tensor _ _)
      ba bb S c.1 l hS]
    exact ha c hc hne
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
    rw [bandRow_tLift_right]
    exact hb u hu hne


variable {na nb : NodeParts P} {ca cb : List GeomEntry × List GeomEntry}

theorem CrossEntryPartsLift.tensor {x : H} {port : Option (Term Letter 𝐀)}
    (ha : CrossEntryPartsLift Cat K r T na ca (permLift x l))
    (hb : CrossEntryPartsLift Cat K r T nb cb l)
    (ho : (∀ d, nb.disc = some d → x = 𝐨 (d.term 𝐊)) ∧ (∀ b, nb.body = some b → x = 𝐨 (b.term 𝐊)))
    (hcs : ∀ b, na.body = some b → ∀ c ∈ ca.2, ∃ d, (d,c.1) ∈ b.family) :
    CrossEntryPartsLift Cat K r T
      ⟨na.disc.bind fun da => nb.disc.map fun db =>
          .local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil)),
        na.body.bind fun ba => nb.body.map fun bb => ba.append bb, port⟩
      (prefE [Step.tens_l] ca.1 ++ prefE [Step.tens_r, Step.tens_l] cb.1,
        ca.2 ++ prefE (tensRs ((na.body.map fun bd => bd.items.length).getD 0)) cb.2) l := by
  constructor
  · intro Δ hΔ
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
    obtain ⟨a,hda,b,hdb,rfl⟩ := hΔ
    rw [ho.1 b hdb] at ha
    exact (ha.1 a hda).pair (hb.1 b hdb)
  · intro B hB
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hB
    obtain ⟨a,hba,b,hbb,rfl⟩ := hB
    simp only [hba, Option.map_some, Option.getD_some]
    rw [ho.2 b hbb] at ha
    exact Record.CrossEntryLift.append (hcs a hba) (ha.2 a hba) (hb.2 b hbb)

variable {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {i o a b : ℕ}

local notation "𝐈" => Record.CrossEntryAt Cat K r leg cands T
local notation "𝐋" => CrossEntryPartsLift Cat K r T
local notation "𝐍" => Record.partsAt' Cat leg cands K r
local notation "𝐞" => Record.wrapEs' Cat K r leg cands
local notation "𝐩" p:arg => Record.childOff Cat K r i [p] o


set_option maxHeartbeats 1500000 in
theorem Record.crossLift_juxt (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (he : r.exprs[i]? = some (.juxt a b)) (hw : WrapNodeAt Cat K r i o)
    (ha : 𝐈 a (𝐩 Step.tens_l)) (hb : 𝐈 b (𝐩 Step.tens_r)) : 𝐈 i o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hai,hbi,hx⟩ := Record.xAt_juxt hw he
  have hwb := (Record.childAt Cat K r hw he .juxtR).2
  have ho := Record.bandRightOut T HD hnc hrot hS (hbi.trans hi) hwb
  intro j v l hp
  rw [hx] at hp
  rw [Record.childOff_tens_l hx] at ha
  rw [Record.childOff_tens_r hx] at hb
  have hA := ha _ _ _ hp.tens_l
  have hB := hb _ _ _ hp.tens_r
  change 𝐋 (𝐍 i) (𝐞 i o) l
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.wrapEs', dite_eq_left hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  simp only [nodeParts, Record.envParts', dite_eq_left hai, dite_eq_left hbi, ite_eq_left hai, ite_eq_left hbi]
  refine CrossEntryPartsLift.tensor (na := 𝐍 a) (nb := 𝐍 b) ?_ ?_ ho ?_
  · rw [Record.childOff_tens_l hx]
    exact hA
  · rw [Record.childOff_tens_r hx]
    exact hB
  · intro B hB c hc
    exact entry_mem_body ((Record.wrapEs'_cover Cat K r leg cands a (𝐩 Step.tens_l)).2 B hB)
      ((Record.wrapEs'_size Cat K r leg cands a (𝐩 Step.tens_l)).2 B hB) hc

set_option maxHeartbeats 1500000 in
theorem Record.crossLift_mtensor (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (he : r.exprs[i]? = some (.mtensor a b)) (hw : WrapNodeAt Cat K r i o)
    (ha : 𝐈 a (𝐩 Step.tens_l)) (hb : 𝐈 b (𝐩 Step.tens_r)) : 𝐈 i o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hai,hbi,hx⟩ := Record.xAt_mtensor hw he
  have hwb := (Record.childAt Cat K r hw he .mtensorR).2
  have ho := Record.bandRightOut T HD hnc hrot hS (hbi.trans hi) hwb
  intro j v l hp
  rw [hx] at hp
  rw [Record.childOff_tens_l hx] at ha
  rw [Record.childOff_tens_r hx] at hb
  have hA := ha _ _ _ hp.tens_l
  have hB := hb _ _ _ hp.tens_r
  change 𝐋 (𝐍 i) (𝐞 i o) l
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.wrapEs', dite_eq_left hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  simp only [nodeParts, Record.envParts', dite_eq_left hai, dite_eq_left hbi, ite_eq_left hai, ite_eq_left hbi]
  refine CrossEntryPartsLift.tensor (na := 𝐍 a) (nb := 𝐍 b) ?_ ?_ ho ?_
  · rw [Record.childOff_tens_l hx]
    exact hA
  · rw [Record.childOff_tens_r hx]
    exact hB
  · intro B hB c hc
    exact entry_mem_body ((Record.wrapEs'_cover Cat K r leg cands a (𝐩 Step.tens_l)).2 B hB)
      ((Record.wrapEs'_size Cat K r leg cands a (𝐩 Step.tens_l)).2 B hB) hc


end SymPlGH.Paper.Section14Record
