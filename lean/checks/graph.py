"""Reconcile the raw graph with the pins and trace both directions."""
from pathlib import Path
from collections import Counter,deque
from audit import ALLOWED,IMPORTANT,PROOF,roots,need,same,write,modules_set,sha
import re,gzip,sys
E="Erdos1189."
T=E+"Transport."
G=E+"Grid."
S=G+"Scalar."
F=E+"erdos_1189.parts."
A=F+"ii.answer"
def ls(base,s):return [base+x for x in s.split()]
LINE=ls(E,"Supply.finite_construction Supply.tune Box.graft_critical Box.rect_critical "
         "Box.Group.product_critical Box.Packing.saturation Binary.escape Low.complete simpson")
CORE=ls(T,"hallValue searchOrders orders generators collectAll discover respond climb "
          "scores components bottleneck item regions fracture") + ls(S,"step dp contest trim takeOne")
CC=E+"Catalogue."
W="Erdos1189BBMST."
INC=E+"Incidence."
Y=T+"Direct."
LOCAL=ls(Y,"survey cut best options conflicts strike witness yes dispatch walk extend augment edge") + \
    ls(T,"batch")+ls(S,"takeOne step contest")
R=E+"Refined."
Z=G+"Stream."
V=T+"Tiling."
B=T+"Split."
STREAM=ls(Z,"query bestNow winner select limits combine joinTest team fight both test "
            "feasible seek moves shrink through prefixSet stock")+ls(S,"one trim")+ls(Y,"best")
ROUTE=ls(V,"ask_fresh ask_info")+ls(Z,"query_eq winner_eq combine_eq outside_iff "
             "fight_eq down_join feasible_choices seek_sound seek_complete advance compulsory prefix_fails")
GAINS=ls(Z,"log_saving any_amount travel_bound one_budget meter_finite charged_bound instances") + \
            [E+"pointwise_linear",G+"cut_saving",G+"few_bad"]
Q=E+"Span."
H=E+"Phase."
COLUMN=ls(Q,"box put accepts reduceCol cancel deduct pack shift amount locate")
DEGREES=ls(Q,"certificate_iff full_span bounded_identity exact_degree reduce_degree lower_degree "
    "leading unbounded Live.cover Live.all select_factor Represents.retain Live.unique Live.rank "
    "square_zero Hittable.separate orthogonal")
CUBE=ls(H,"rank_iff unproject projected_mem rescale projected average sum_rotate character_sum "
    "rotate_factor letter_mod letter_inj read_balance encoded")+ls(Q,"accepts_iff accepts_over space_reduce read_deduct")
MINOR=ls(H,"blocks test_pool block_eq space_clip clip_match member distinct vertex face_cons "
    "at_least increase partial_test")
P=E+"Pattern."
D=E+"Row."
DIAG=ls(D,"marked hitSets minimal residual pivots diagonal stripe rows")+ls(H,"vertices balance load")+\
    ls(Q,"box cancel deduct locate")
RESTR=ls(D,"screen_iff screen_sound screen_complete screen_sep highest_wins highest_exact "
          "placement_rows independent all_cells")+ls(H,"projected rescale")+ls(Q,"exact_degree unbounded")
BLOCKS=ls(D,"minimal_iff hit_wins hit_complete irred_pattern mem_marked flagged_iff one_elimination "
           "highest_wins highest_exact independent all_cells placement_rows")+ls(Q,"exact_degree unbounded")
PRICE=ls(P,"sum_gap flat_iff endpoints vanished listen_cube read_all separate trace_support")
J=E+"Fibre."
FIBRE=ls(J,"radical contradiction_at Ghost.all ghost_step select inactive peak_eigen peak_ne "
         "interpolate point_peak face_degree small_kernel in_range private_hit")+ls(Q,"reduce_degree orthogonal")
FIXED=FIBRE+ls(J,"projected_kernel all_classes project_same write_surj write_inj") + \
        ls(H,"projected_mem unproject rescale average")
RECOVER=ls(J,"compare_marks internal ladder residue_ne step_frequency frequency inv_wave wave "
        "read_support residue_expansion read_difference bridge_value meet telescope")
POL=E+"Modular."
EXT=ls(POL,"outside_over change_space read_unit")+ls(Q,"accepts_over space_reduce read_deduct")
LEAF=E+"Camino."
PROJECTION=ls(LEAF,"wasted mass parcel kills vanishes spurious sum_balance sum_cell lift_cube lift_shift enough two")
HOLE=ls(LEAF,"false_cover rectangles either bound_all bound loses")
SP=E+"Spectral."
GUARD=ls(SP,"admissible projected_zero ratio_action usable string code")+ls(H,"unproject average")
DISTINCT=GUARD+ls(SP,"identify_inj stationary separate same_pitch pitch_value relative strip slice_power recenter lift_test")
CANDIDATES=ls(SP,"string_limit budget delta finite_strings finite_panel nil_term")
NOSHIFT=ls(J,"Placed sample symbol decode writePoint rowRead Fits initial Known")+ls(H,"marks rotate letter")
SW=E+"Sweep."
RUN=ls(SW,"advance attempt visit unblocked tag predict bare testRow input row neighbors corner more register stock order scan incoming target characteristic")+ls(Q,"box amount cancel deduct indexOf")+ls(D,"residual")
STOP=ls(SW,"packet_scan packet_next emit stable_next pivot_if_loss transpose piece shape_iff name_cell old_iff suitable no_retreat arrived no_origin_reader winning_relation intercepted early exact_tag test_kill tag_read scale_test present permitted sizes")+ls(D,"outside_iff must_win independent placement_rows")+ls(E,"prime_multiplicity power_bound")
SHEET=ls(SW,"certify positive confirms independent_check amountDue printed_obstruction no_origin_reader winning_relation transpose price_cell read_neighbors")+ls(D,"placement_rows")
AD=E+"Adaptive."
SS=E+"Search."
CP=E+"Cross."
GL=E+"Global."
PF=E+"Profile."
TP=E+"Tape."
RG=E+"Register."
BR=E+"Barrier."
WORDS=ls(SS,"signal fits compact part extendBy bill code")+ls(Q,"accepts reduceCol deduct pack amount indexOf put")
ASK=WORDS+ls(SS,"grade harvest select candidates eligible")+ls(H,"load")+ls(SW,"target")
REP=ls(SS,"value splits cost_sum payout retain cheaper same fresh least safe found")+ls(Q,"accepts_over")
CORRECT=ls(AD,"run_ok drive_ok new_set unused next effects grows recorded chosen stages exact_when exact enlargement total")
PAIR=ls(CP,"advance valAt rowAt colAt change direction tick byCol byRow dot")+ls(GL,"select lower")+ASK
INNER=ls(CP,"zero_row zero_column direction_at changes advances agree charge located_next lead row_keys")
RECON=ls(GL,"opposite reflected down up column fit_ok improved new_row allowed inconsistent zero_value exchange switch")
IMPLICIT=ls(PF,"learn inspect box lowest strongest feasible core prune peel live test fit query harvest grade types donor recipient")+PAIR+ls(Y,"yes dispatch walk extend augment")+ls(S,"trim")+ls(D,"via widen")
SEL=ls(PF,"same_box equation agrees identical ask_iff feasible_iff kept inside_irreducible interval oracle representable decision test_ok fit_ok correct rows cheaper same transfer_source transfer_target donors recipients aligns same_count")+ls(SS,"retain value")
UNWRAP=ls(GL,"oracle enough forces")+ls(CP,"full works solves_dual wins improved fit")+ls(AD,"independent handles")+ls(D,"outside_iff")+ls(SW,"no_origin_reader")
PROJ=ls(RG,"checks stable Machine")+ls(TP,"inspect firstTest secondTest debit gate tally used presentAt faults outlier excess cost lifted atOrigin reveals")+ls(RG,"times plus fold allOf count remainder")
CODE=ls(RG,"test_iff sound contains complete projection maps")+ls(TP,"inspect_iff reveal_iff first_iff second_iff debit_score cost_score gate_score lifted_score fault_score tally_score confined_score sufficient contributor detects obeys hits_cover serial_onto ledger_iff fault_zero")+ls(SW,"no_origin_reader present")
DEPTH=ls(BR,"divisor_depth embedded excludes overdetermined kills shadows assignment puncture move_avoids disjoint rotate_matching upper det_step")+ls(E,"erdos_1189.variants.sun")
CPR=E+"Compression."
PACKED=ls(CPR,"certificate compact budget layerSize single measure cut slab_value paste_word hinge_score hinge_size count_bound reprice truncate assemble balancing_width balancing_score reclaim_score path_total bad_count reconcile combined account sheet_score inv_score sheet_size inv_size")
DIAL=BR+"Dial."
HANDS=ls(DIAL,"critical extra_dvd pack proper_subset irreducible incomplete different surjects moving full weighted")+ls(E,"Box.Packing.irreducible Low.low_nat")+ls(BR,"compatible det_step kills shadows full_walks")+ls(SW,"winning_relation transpose")
VETO=ls(DIAL,"denies shift extend_pass padded")+ls(E,"Pattern.deadline")
GAP=E+"RankGap."
IG=E+"Indicator."
SCORES=ls(GAP,"mass survivors spoiled gain census names slots pin joint tag point repeatAt stamp")+ls(SW,"register")+ls(D,"table")+ls(H,"matrix")+ls(Q,"accepts")+ls(PF,"core")
DIFF=ls(GAP,"measured exact_count balance number unwanted total survives consumed jump names_spec falls rises absent separates spread raised")+ls(D,"highest_wins placement_rows")+ls(Q,"exact_degree unbounded")
CHECKOUT=ls(IG,"tests mask cap test gap weight mono forward backward fit owed pin sumOf scan inspect budget grade safe cut change omitAt ask answer verified reveal limit subtotal sumAt contract restrictTo")+ls(RG,"checks stable Machine times plus minus fold total reletter allOf count")
PASS=ls(IG,"tests_iff measured sound left_ok right_ok forward_iff index_iff correct positive negative orthogonal drop_score drop_zero safe_iff exact contract_sum two_words at_degree distribution totals")+ls(RG,"test_iff projection")+ls(Q,"exact_degree unbounded")+ls(E,"irreducible_iff_deletions")
KRY=E+"Krylov."
SYN=E+"Synthesis."
PROCESS=ls(KRY,"Scheme.project Scheme.go Scheme.reduce Scheme.ratio Scheme.dropAlong")+ls(SYN,"whole act result mix scalar inner sumExponents diagonal divide normalized cost layer moment polynomial")+ls(IG,"contract forward backward fit constantAt pin mono")+ls(RG,"times plus fold allOf Machine")
LOGIC=ls(KRY,"Model.split Model.loop Model.advance Model.ceiling Model.rest Model.keep Model.clear Model.zero_iff")+ls(SYN,"split whole_model inner_dot scalar_dot divided diagonal_model commute expand duality fwd_sum back_sum action cost_value layer_value moment_score moment_read row_sum")
DIRECT=PROCESS+ls(SYN,"accept readout amount")+ls(IG,"change omitAt subtotal sumAt limit grade sites")+ls(PF,"peel core")
WIRE=ls(SYN,"make record agreeAt debitAt balanceAt fix remove")+ls(IG,"verified safe reveal")+ls(RG,"checks")
OUTPUT=LOGIC+ls(SYN,"no_mass square compatible zero_weight vanishes settle normalize records combined paid_up builds satisfies safe_fix read erasures same")+ls(IG,"distribution correct orthogonal measured sound positive negative")+ls(Q,"exact_degree unbounded")
OB=E+"Orbit."
SL=E+"Selective."
CYCLIC=ls(OB,"program every permit refuse seed spread congruent free collect star complement exclude anyOf forget completeLine finish")+ls(RG,"Machine allOf fold plus times remainder")+ls(IG,"ask omitAt")
PHASES=ls(OB,"reads permit_value refuse_value every_value allowed forget_value all_points failed_iff invariant confined_all in_exclude in_product closed product turn_sum seed_value component gather_move gather_vary disjunction from_integers to_integers")+ls(E,"irreducible_iff_deletions")
TOTALS=CYCLIC+ls(OB,"box")+ls(IG,"subtotal sumAt sites grade contract")+ls(PF,"peel core")
ACCOUNT=PHASES+ls(OB,"weighted number volume")+ls(IG,"at_degree contract_sum two_words")
CHOSEN=TOTALS+ls(OB,"best heightBound growTo")+ls(IG,"pick")+[S+"trim"]
PROVEN=CHOSEN+ACCOUNT+ls(OB,"present enough catches choose positive optimal")+ls(D,"greedy Dominant.least")+ls(PF,"kept")
MAXPAY=CYCLIC+ls(OB,"priceAt records focus maximumSum")+ls(SL,"winners bank column keep thin fork")+ls(T,"bestMass")+ls(IG,"grade sites")+ls(PF,"core")
HK=E+"Hankel."
PK=E+"Packed."
CUTS=ls(HK,"certificate optimal required fixed_rank faces build strip inserted shift observe pad retract verified obtained spelled verify")+ls(RG,"checks stable complete sound projection")
LIGHT=CUTS+ls(HK,"provider fits_bound count few growing half across cut cost_word mask bound limit floor square")
REDUCED=ls(PK,"deletions accept projected cover rounds transform block")+ls(OB,"refuse finish free congruent collect seed star minusAt complement mult")+ls(RG,"Machine allOf fold plus times remainder")+ls(IG,"ask omitAt")
FAST=REDUCED+ls(PK,"run Passes amount tableAt")+ls(IG,"subtotal sumAt sites grade contract")+ls(PF,"peel core")
OPT=FAST+ls(PK,"winner ceiling raiseTo")+ls(IG,"pick")+[S+"trim"]
PAID=ls(PK,"certified sound short accept_ok deletions_ok agrees correct cover_ok transform_ok block_ok both shrink small_charge valid contracted")+ls(HK,"preserves equal verify read_mask")+ls(RG,"sound")
HIT=OPT+PAID+PROVEN+ls(PK,"exact_at same_ceiling same_pick same_winner distribution")
PV=E+"Pivot."
RT=E+"Rotation."
INTERPOLATE=ls(PV,"peak pieces solve testing steps findRow row next outer bank extend choose probes labels encode decode arm wire")+ls(HK,"right left join")+ls(SL,"order")
PROOF_CUT=INTERPOLATE+ls(PV,"correct aligned connected next_column unchanged indistinguishable recover_all determine propagate substitute better compare_right recovers blind code")
NOFALL=ls(PV,"implements peak_le parts_le length_le fall")+ls(HK,"fits_bound count few mask cut cost_word square")
PASSES=INTERPOLATE+ls(PV,"passes reduce compact")+ls(IG,"sites")+ls(PF,"peel core")
BINARY=INTERPOLATE+ls(PV,"assignment expand pick shortlist compact reduce final")+ls(RT,"solve gate indicator essential required erased exactSize positiveRows negative allAt reset placement cosets start double rotate levels pass alphabet bill chosen")+ls(RG,"Machine allOf count plus times reletter minus")+ls(IG,"sites")+ls(PF,"peel core")
AFFIRM=PROOF_CUT+NOFALL+ls(RT,"live reads_all critical rejected need_value erase_value coverable excluded single_site quantified same_letter full_extension places complete_line first_line across doubled block rotated starting works fidelity")+ls(OB,"grow to_integers from_integers")+ls(E,"irreducible_iff_deletions")
SELECTOR=BINARY+AFFIRM+ls(RT,"solved recognized choices charges order")+ls(PV,"minimizes least cheaper expands")
OPTIMUM=SELECTOR+ls(RT,"winner horizon increase found reached smaller_impossible negative_iff heights tall")+ls(PV,"empty none_iff")+ls(E,"sharp_maximum")
FL=E+"Flags."
NEST=INTERPOLATE+ls(PV,"reduce compact")+ls(RT,"placement cosets double rotate start pass alphabet")+ls(IG,"sites")+ls(PF,"peel core")+ls(FL,"board solveBox finalists table keep least tag bucket productive finish flow allow skip sendAll send initial seen")
NESTPROOF=NEST+PROOF_CUT+NOFALL+ls(RT,"works fidelity places complete_line first_line across doubled block rotated starting")+ls(OB,"to_integers from_integers")+ls(FL,"optimal_final improved legal_final represent save_step saved chosen_least active skip_dead allow_dead irreducible minimal win test possible_next lost_next absent_both on_first on_either on_send on_all")
FASTHEIGHT=NESTPROOF+ls(FL,"winner horizon increase found reached smaller_impossible negative_box heightPrice")+ls(RT,"heights")+ls(E,"sharp_maximum")
MUST={
    FL+"rule":NEST+ls(FL,"winner horizon increase heightPrice")+ls(RT,"Binary"),
    FL+"optimal":FASTHEIGHT,
    FL+"richest":NESTPROOF+ls(RT,"sums")+ls(T,"rationalMass"),
    FL+"binary_records":ls(FL,"records identify injective_keys unique_key legal_keys table keep tag flow"),
    FL+"answer":FASTHEIGHT+ls(FL,"optimal returns")+ls(RT,"marks readMarks interpreted nonempty_marks usable recovered")+ls(OB,"realizes_of")+ls(PV,"assignment pick shortlist minimizes empty")+[F+"ii"],
    PV+"compact":INTERPOLATE,
    PV+"optimal_width":PROOF_CUT+ls(PV,"peak_le parts_le length_le fall")+ls(HK,"required fixed_rank"),
    PV+"implements":PROOF_CUT+NOFALL[1:],
    PV+"passes":[n for n in PASSES if n!=PV+"passes"],
    PV+"joint":PASSES+PROOF_CUT+NOFALL+ls(PV,"ready")+ls(PK,"answer population maximum_exact returns")+ls(E,"sharp_maximum")+[F+"ii"],
    RT+"rule":BINARY+ls(RT,"winner horizon increase tall Binary"),
    RT+"marks":INTERPOLATE+ls(RT,"allowed readMarks unmark pass placement cosets double rotate start")+ls(PV,"assignment pick shortlist reduce compact"),
    RT+"payoff":BINARY+ls(RT,"rich Binary")+ls(T,"rationalMass"),
    RT+"optimal":OPTIMUM,
    RT+"payoff_exact":SELECTOR+ls(RT,"richest upper_box payoff sums rich negative_iff"),
    RT+"answer":OPTIMUM+ls(RT,"marks readMarks interpreted nonempty_marks usable recovered optimal returns")+ls(OB,"realizes_of")+[F+"ii"],
    HK+"certificate":[z for z in CUTS if z!=HK+"certificate"],
    PK+"available":LIGHT+ls(PK,"compressors short sound certified"),
    PK+"run":REDUCED,
    PK+"rule":OPT,
    PK+"totalPrice":REDUCED+ls(PK,"run tableAt price")+ls(OB,"records focus")+ls(SL,"winners bank thin fork")+ls(T,"bestMass"),
    PK+"reads":REDUCED+PHASES+[n for n in PAID if n!=PK+"certified"],
    PK+"beam":ls(PK,"final_width certified short")+ls(OB,"record_limit")+ls(SL,"limit bank_width"),
    PK+"maximum_exact":PHASES+PAID+ls(PK,"price_exact transfer better")+ls(OB,"maximum_exact")+ls(SL,"enough eligible"),
    PK+"threshold":FAST+PAID+ACCOUNT+ls(OB,"threshold")+ls(PK,"exact_at"),
    PK+"answer":HIT+ls(PK,"marks recover step availableAt same_marks same_step")+ls(OB,"answer filled next_ok evaluation"),
    PK+"joint":LIGHT+HIT+ls(PK,"available population maximum_exact answer returns")+ls(E,"sharp_maximum")+[F+"ii"],

    OB+"rule":CHOSEN,
    OB+"program":CYCLIC[1:]+[OB+"minusAt"],
    OB+"reads":CYCLIC+PHASES[1:],
    OB+"threshold":TOTALS+ACCOUNT+ls(OB,"present zero"),
    OB+"answer":PROVEN+ls(OB,"attained marks marking recovered realizes_of filled next_ok choices evaluate evaluation angle_score grow"),
    OB+"returns":PROVEN+[F+"ii"],
    OB+"maximumSum":[n for n in MAXPAY if n!=OB+"maximumSum"]+[IG+"bits"],
    OB+"maximum_exact":MAXPAY+PHASES+ls(OB,"valid local_maximum dominates focused")+ls(SL,"eligible enough substitute witness represented")+ls(PF,"kept"),
    OB+"all":TOTALS+ACCOUNT+ls(E,"sharp_maximum"),
    OB+"jump":TOTALS+ACCOUNT,
    OB+"record_limit":ls(OB,"records focus")+ls(SL,"limit bank_width width size")+ls(RG,"widths count_width"),

    SYN+"make":PROCESS+ls(SYN,"record agreeAt debitAt balanceAt liftBy"),
    SYN+"builds":PROCESS+LOGIC+ls(SYN,"no_mass square settle normalize records combined paid_up satisfies safe_fix"),
    SYN+"amount":DIRECT,
    SYN+"rule":DIRECT+ls(SYN,"expandTo optimizer")+ls(IG,"pick")+[S+"trim"],
    SYN+"threshold":DIRECT+OUTPUT+ls(SYN,"measure count")+ls(GAP,"exact_at measured")+ls(PF,"kept"),
    SYN+"population":DIRECT+OUTPUT+ls(SYN,"measure count")+ls(GAP,"all"),
    SYN+"through":DIRECT+OUTPUT+ls(GAP,"through"),
    SYN+"attained":DIRECT+OUTPUT+ls(SYN,"optimizer optimal witness coincide")+ls(IG,"recover pick")+ls(D,"greedy Dominant.least")+ls(PF,"kept"),
    SYN+"returns":DIRECT+OUTPUT+ls(SYN,"optimizer optimal witness coincide")+ls(IG,"recover pick")+ls(D,"greedy Dominant.least")+[F+"ii"],

    GAP+"formula":SCORES+DIFF+ls(GAP,"identity dimension rank_step one_more finite")+ls(Q,"accepts_iff"),
    GAP+"solve":SCORES+ls(GAP,"bisect ceiling"),
    GAP+"all":SCORES+DIFF+ls(E,"sharp_maximum"),
    GAP+"returns":SCORES+DIFF+ls(GAP,"exact halving doubled possible none_below exact_at")+[F+"ii"],
    IG+"evidence":CHECKOUT,
    IG+"certificate":CHECKOUT+PASS+ls(IG,"minimum counted complete exist_tests finish exists_verified package_tests planar binary")+ls(PF,"kept")+ls(GAP,"exact_at measured"),
    IG+"output":CHECKOUT+PASS+ls(IG,"minimum counted recover pick positive_iff")+ls(S,"trim")+ls(D,"greedy Dominant.least")+ls(PF,"kept"),
    IG+"all_orders":PASS+ls(IG,"counted")+ls(GAP,"all"),
    IG+"spectrum":PASS+ls(IG,"counted")+ls(GAP,"through"),

    DIAL+"minimum":HANDS+ls(DIAL,"measure threshold growing")+ls(BR,"embedded excludes"),
    DIAL+"vouchers":HANDS+ls(DIAL,"measure survivor survives_core priced")+ls(BR,"excludes")+ls(PF,"kept clear_iff representable verify"),
    DIAL+"depth":HANDS+VETO+ls(DIAL,"measure survivor lower_signed"),
    DIAL+"deletion":[n for n in HANDS if n not in ls(DIAL,"critical irreducible")+ls(E,"Box.Packing.irreducible")]+VETO,
    CPR+"no_loss":PACKED+ls(TP,"inspect_iff same_depth detects necessary certificate_needed")+ls(RG,"test_iff width"),
    CPR+"returns":PACKED+ls(CPR,"by_width no_loss")+ls(GL,"enough")+[F+"ii"],

    PF+"clears":ls(PF,"query harvest grade types")+WORDS,
    PF+"verify":ls(PF,"pair clears rejects monochrome kept recipients correct cheaper clear_iff representable")+ls(GL,"forces alternative")+ls(SW,"no_origin_reader")+ls(T,"Positive.open_of"),
    PF+"exact_pair":ls(PF,"verify necessary produces oracle decision test_ok clears")+UNWRAP,
    PF+"fixed_point":ls(PF,"peel prune fewer"),
    PF+"solve":IMPLICIT,
    PF+"returns":IMPLICIT+SEL+INNER+RECON+UNWRAP+ls(D,"Correct.result inBox_correct learn_ok strongest_basis")+[F+"ii"],
    PF+"rounds":[n for n in SEL if n!=PF+"same_box"]+ls(D,"rounds learn_ok greedy")+ls(PF,"low_eq precursor_eq"),
    PF+"oracle":ls(PF,"representable decision test_ok fit_ok correct cheaper same")+ls(GL,"oracle alternative")+RECON,
    GL+"solve":PAIR+ls(GL,"execute learn first ask conflict clash test fit decideBox")+ls(D,"via widen")+ls(S,"trim"),
    GL+"returns":INNER+RECON+UNWRAP+ls(GL,"accepted read correct at_first greed confirmed exact")+[F+"ii"],
    GL+"alternative":RECON+INNER+ls(GL,"incompatible test_ok clash obstruction")+REP,
    GL+"at_depth":ls(GL,"catalogue sufficient accepted produced correct at_first greed confirmed alternative")+ls(SS,"retain"),
    GL+"deeper":ls(GL,"lift_vector original pad"),
    CP+"solve":ls(CP,"engine dual fit locateColumn mirror direction rowAt colAt change tick byRow byCol")+ASK+ls(AD,"follow answer run drive choose update test"),
    CP+"returns":REP+INNER+ls(CP,"wins isolates entries detects reversed reflection improved run_ok works exact_at")+ls(AD,"optimum follow_ok independent run_ok effects recorded grows")+[F+"ii"],
    CP+"rounds":ls(AD,"total stages drive_ok effects recorded grows used unused"),
    CP+"threshold":ls(CP,"full sparse works")+ls(SW,"single certify"),
    AD+"returns":ls(AD,"legitimate_byRows byRows_ok win new_failure train pivot local_sound patch_sound optimum follow_ok effects recorded grows independent")+REP,
    SS+"width":ls(SS,"rank grows bounded part compact signal")+ls(Q,"accepts_over"),
    TP+"inspect":PROJ,
    TP+"accept":PROJ+CODE,
    TP+"exact_threshold":CODE+ls(TP,"optimizer factorized realization necessary guaranteed complete supply certificate_needed")+ls(RG,"table table_score")+ls(SW,"all_emissions"),
    TP+"returns":ls(TP,"accept optimizer exact_threshold")+[F+"ii"],
    TP+"catalogue":ls(TP,"recover visible_iff contributor detects"),
    TP+"first_width":ls(TP,"gate_width debit_width tally_width")+ls(RG,"widths"),
    TP+"second_width":ls(TP,"outlier_width faults_width debit_width")+ls(RG,"widths fold_width"),
    TP+"same_depth":ls(TP,"build_at implies_record complete realization accept")+ls(GL,"print test_ok catalogue sufficient"),
    TP+"by_outputs":ls(TP,"same_depth")+ls(GL,"at_depth"),
    TP+"depth_needed":ls(TP,"implies_record accept")+ls(BR,"growing")+DEPTH,
    BR+"pointwise":DEPTH+ls(BR,"growing")+ls(SW,"single"),
    BR+"catalogue":DEPTH,
    SW+"solve":RUN,
    SW+"returns":RUN+STOP+ls(SW,"exact_at throughHeight_next all_emissions guaranteed read_none read_least advance_ok"),
    SW+"early_optimum":STOP+ls(SW,"validated read_least read_none"),
    SW+"spectrum":ls(SW,"emitted reports present"),
    SW+"single":SHEET+ls(SW,"record caseFile spectrum"),
    SW+"exact_threshold":SHEET+STOP+ls(SW,"one_vector single sparse measured inactive weights delivered made read_weights"),
    SW+"confirms":ls(SW,"unblocked ledger amountDue target neighbors corner"),

    SP+"spanning":ls(SP,"flow")+ls(J,"fixedWindow window")+ls(H,"project matrix vertices balance load"),
    SP+"spanning_iff":ls(SP,"usable spanning flow"),
    SP+"short_bound":DISTINCT+CANDIDATES,
    SP+"guarantee":FIXED+DISTINCT+CANDIDATES+ls(SP,"short_bound full_grade enough_links span_steps span_bridge link_test complete_moves first_placement")+ls(J,"ladder internal shift_surjective projected_number"),
    SP+"digits":GUARD+ls(SP,"read_digit combined iterates extracted clean_code aggregate realizes point_factor assembled signed_map"),
    SP+"branch_limit":CANDIDATES+ls(SP,"branches assembled combine"),

    LEAF+"wrong_prime":PROJECTION+HOLE+ls(LEAF,"five none")+ls(POL,"plain outside_over"),
    LEAF+"false_flag":PROJECTION+HOLE+ls(LEAF,"to_diagonal")+ls(D,"mem_marked stripe_hit stripe_miss read_clip"),
    POL+"plain":ls(POL,"root_test grid_ones change_space read_unit")+ls(Q,"accepts_over space_reduce read_deduct")+
        ls(H,"unproject invertible_length projected_mem rescale encoded")+DEGREES,
    POL+"criterion":EXT+ls(POL,"early filtered grid_ones keep_ones")+
        ls(D,"pass_sound pass_complete screen_sep highest_wins highest_exact placement_rows")+ls(Q,"exact_degree unbounded"),
    POL+"flag":EXT+ls(POL,"row_ones")+ls(D,"outside_iff must_win independent placement_rows"),
    POL+"solve":ls(POL,"flags castUnit choices pick prime")+ls(D,"pivots residual via widen diagonal stripe rows")+
        ls(Q,"box cancel deduct locate")+ls(H,"balance load vertices"),
    POL+"returns":EXT+ls(POL,"choices_eq flags_eq prime_spec prime_box good bad_primes flag solve_eq")+
        BLOCKS+ls(D,"returns")+[F+"ii"],
    J+"number":FIBRE+ls(J,"kernel full_values drop_surjective point_finite"),
    J+"both":FIXED+ls(J,"unprojected projected_number number class_finite first_iff"),
    J+"irreducible_classes":FIXED+[J+"both"],
    J+"joint":ls(J,"action Link Short projectedRelations window")+ls(H,"project matrix vertices balance load"),
    J+"joint_iff":FIXED+ls(J,"joint graph_iff same_values shift_surjective symbol_action shift_fixed"),
    J+"determined":RECOVER+ls(J,"read_marks translate agree crt"),
    J+"decode":RECOVER+FIXED+ls(J,"joint_iff graph_iff shift_surjective translate crt rotate_solves"),

    D+"solve":DIAG+ls(D,"first layer via widen"),
    D+"returns":BLOCKS+ls(D,"first_correct first_eq Correct.result Correct.value")+[F+"ii"],
    D+"minimal_iff":BLOCKS[1:],
    D+"spectrum":BLOCKS+[D+"layer_iff"],
    D+"screen_iff":RESTR[1:],
    D+"unbranched":ls(D,"via widen inBox assessRows learn stock lowest strongest possible "
            "screen free toTarget table keep")+ls(Y,"conflicts yes dispatch walk")+ls(H,"matrix vertices balance load")+
            COLUMN+[S+"trim"],
    D+"unbranched_exact":RESTR+ls(D,"rounds learn_ok at_lowest lowest_spec strongest_basis "
            "newest Dominant.strongest Dominant.least choose_ok possible_iff greedy priority "
            "certifies Correct.result")+[F+"ii"],
    P+"prices":PRICE+ls(P,"same_groups same_trace finite_test simple_rule dual_iff")+CUBE+DEGREES,
    P+"plain_insufficient":ls(P,"many six binary_packet ternary_packet packed no_room nine_not "
            "no_price triangle partitioned digits prices"),
    P+"exact_minimum":RESTR+PRICE+ls(P,"pair excludes lower_record genuine deletion_record exhaustive "
            "denies deadline no_pricing ticket balances price_rule dual_part null_iff read_keep"),
    P+"sparse_test":ls(P,"same_span compress low_degree irrelevant_token irrelevant change_one "
            "no_pricing ticket balances"),
    P+"exact_six":PRICE+ls(P,"all_before lower_views upper_irred upper_views top_cover lower_cover "
            "forced_face forced_value price_rule dual_part")+ls(D,"screen_complete placement_rows")+
            [E+"Small.pool23",G+"pool_mem"],
    Q+"solve":ls(Q,"expand probe survey query offered winner retrieve degrees")+
        ls(H,"master matrix block clip balance vertices load")+COLUMN+
        ls(B,"zones carve evades")+ls(Y,"witness yes dispatch walk best")+ls(S,"one trim"),
    Q+"returns":ls(Q,"solve_eq expand_eq probe_eq survey_eq query_eq winner_eq retrieve_eq degrees_eq")+
        ls(B,"returns survey_sound survey_complete")+MINOR+CUBE+DEGREES,
    Q+"available_eq":ls(Q,"exclude_iff rejects_iff space_eq column_eq accepts_iff encoded")+DEGREES,
    H+"whole":CUBE+DEGREES,
    H+"irreducible":MINOR+CUBE+DEGREES,
    H+"entry":ls(H,"amount_one distinct member face_set vertex face_cons nodup_shift mem_shift"),
    H+"zero_one":ls(H,"amount_one distinct member"),

    B+"solve":ls(B,"expand readBox boxAt survey zones carve evades")+ls(Y,"witness yes dispatch walk")+STREAM,
    B+"returns":ls(B,"expand_sound read_result first lowerBox survey_sound survey_complete "
                     "carve_sound carve_complete pivot_exists pivot_valid")+ROUTE+[F+"ii"],
    B+"savings":ls(B,"eq_minimax chargeTree_le zone_sum zones_disjoint carve_disjoint")+GAINS,
    Z+"solve":ls(Z,"expand box descent")+ls(V,"parts traces ceiling Fits")+STREAM,
    Z+"returns":ls(Z,"solve_eq descent_eq")+ls(V,"compute_exact visit_complete "
        "visit_sound tile_partition Trace.rank Trace.unique maximal_full stuck_many Bound.meet")+ROUTE,
    Z+"logarithmic":ls(V,"toll_le part_sum part_disjoint part_unique")+GAINS,
    Z+"split_attempts":ls(Z,"outside_charge combined zone_recover fee_le cone_sum count_mono"),
    Z+"charged_attempts":ls(Z,"attempts fee_le cone_sum cone_split count_mono"),
    Z+"local_charge":ls(Z,"attempts"),
    R+"second_order":ls(R,"coefficient_exact term_sum summable_bonus residual_limit lower_open upper_open "
                     "payout_limit log_limit paid_limit M_limit refined_estimate"),
    R+"refined_estimate":ls(R,"Window.uniform Window.close Window.edge_total Window.return_price "
            "Window.log_upper Window.sufficient all_orders finite_count Window.rules "
            "Reading.encode Reading.single_budget Reading.tail_budget Reading.order Reading.pair_tail "
            "decide_length Route.row_charge mail_budget subtotal_bound Route.overall deficit separation "
            "refined_lower build_prefix charge_choose many_to_count finish_binary radius_limit H_limit "
            "expense_limit comes_all greedy_exact")+ls(INC,"charge_certificate heavy_total integer_iff")+
            ["Count1189.primeLimit","Count1189.Path.anchored"],

    Y+"evaluate":ls(Y,"solve search insideBox assess train")+ls(T,"promote climb")+LOCAL,
    Y+"denies":LOCAL+[T+"Wins"],
    Y+"decisive":ls(Y,"assess_ok survey_first survey_short survey_reassign cut_complete cut_sound "
                        "strike_branch rerouted stuck optimal dispatch_ok"),
    Y+"equal_minimax":ls(Y,"box_eq optimal no_answer")+ls(T,"orders_iff"),
    Y+"answers":ls(Y,"decisive dual_exact hits_all learned_pair certificate pair_sound attains_iff "
                      "before reduce_height")+[F+"ii"],
    INC+"all_choices":ls(INC,"families close_exact open_exact compressed pack_win unpack_win adjunction openBlocks confirms deflates"),
    INC+"transfer":ls(INC,"families close_exact open_exact compressed openBlocks"),
    INC+"with_copies":ls(INC,"deficit realizes_min bounds_min enough_slots seats_needed blanks projectTo"),
    INC+"copies_core":ls(INC,"core_erase extend_win with_copies realizes_min bounds_min enough_slots seats_needed blanks"),
    INC+"peel":ls(INC,"pack collapse uses"),
    INC+"integer_peel":ls(INC,"peel_step merge_iff core_compressed projected_bound one_digit "
                           "integer_iff words_iff")+ls(E,"modEq_iff_words letters_surjective"),
    INC+"merge_all":ls(INC,"compressed one_digit pack_win unpack_win"),
    INC+"integer_degree":ls(INC,"local_bound projected_bound"),
    INC+"charge_certificate":ls(INC,"timeline_exists continuation reserve_slots improve escape "
                       "batch_exists quiet surviving loss_factor row_risk alloc_exists "
                       "double_charge count_fresh single_disjoint"),

    CC+"exactList":ls(CC,"tests")+ls(G,"sparse walk")+ls(W,"candidates packet menu choosePlan slotDivs allSlots"),
    CC+"exact_count":ls(CC,"mem_exact one_iff complete sound")+ls(G,"sparse_sub sparse_complete period_iff")+
        ls(W,"packet_ok candidates_ok iterated_round_decomp"),
    CC+"mass_exact":ls(CC,"mass mem_exact")+ls(T,"bestMass cast_mass"),
    CC+"heights_eq":ls(CC,"heights mem_exact"),
    CC+"output_power":ls(CC,"overhead size_bound log_cost")+ls(W,"volume_bound volume_le packet_bound plan_analytic")+
        ["Count1189.below","Count1189.primeLimit"],
    IMPORTANT[0]: [F+"ii",A,E+"sharp_maximum",S+"feasible_iff",S+"contest_ok",G+"dichotomy"]+
        ls(T,"hallValue_exact searchOrders_ok order_exists score_below component_iff "
             "generators_ok missing discover_ok first_terminal bottleneck_le"),
    T+"hunt_exact":ls(T,"report_ok learn_ok regions_large")+[S+"feasible_iff",S+"contest_ok",G+"dichotomy"],
    T+"hunt":ls(T,"bisect expand result report learn regions fracture listen climb")+ls(S,"step dp contest trim takeOne"),
    T+"hallValue_eq":ls(T,"hunt_of_least hallValue_exact"),
    T+"allHeights_iff":ls(T,"spectrum_iff terminal_iff component_iff generator_rep"),
    T+"terminal_description":ls(T,"bottleneck_le"),
    T+"byMass_exact":ls(T,"massAt_exact selected_complete greedy_deficit tight_all Earlier.pairing"),
    T+"byMass":ls(T,"bestMass massAt selected cheapest refined generators"),
    IMPORTANT[1]: [F+"i","Count1189.asymptotic","Count1189.primeLimit",
                   "Count1189.finiteCounts","Erdos1189BBMST.bbmst_main"],
    IMPORTANT[2]: [F+"iii",E+"reciprocal_bounds",E+"Supply.joint",E+"reciprocal_upper"]+LINE,
    IMPORTANT[3]: [F+"iv",E+"erdos_1189.variants.sun",E+"sun_covers",E+"sun_forced",E+"simpson"],
    A:CORE,
    E+"minimum_theta":[E+"minimum_linear",E+"Supply.construction",G+"size_lower"]+LINE,
    T+"accept_value":[T+"accept_iff",T+"approves_no",T+"genuine_iff",T+"blank_sound"],
    T+"strategies":[T+"hunt_eq",T+"solve_eq"],
    S+"scalar_comparison":[G+"raw_assignments",S+"scalar_saving",S+"cache_bound",G+"all_pools_saving"],
    T+"endpoint":[T+"replacement"],
    E+"Small.values":ls(E,"Small.irr7 Small.irr8 Small.irr9 Small.five_jump"),
    E+"Small.premature":ls(E,"Small.irr8 Small.first_only Small.second_only")}
OLD=ls(E,"formula formulaExtrema coefficient_extrema")
NONLOCAL=OLD+[CC+"exactList",W+"packet"]+ls(E,"catalogue IsCoveringSet IsIrreducibleCoveringSet")+\
    ls(T,"generators hallValue Leads maxima top basis edges solve regions hunt") + \
    ls(G,"portfolio pivots table minimum") + ["Nat.find"]
TABLES=NONLOCAL+ls(S,"dp step contest takeOne")+ls(Y,"train survey cut")+ls(T,"climb batch")
NOMARKS=TABLES+ls(V,"parts traces Fits ask")+ls(Z,"query combine fight seek")+\
    ls(Q,"solve matrix rejects available rejectAt marks Hittable columns certificate parse delta space")+\
    ls(H,"rotate project letter marks available")+ls(P,"prices score")
INDEP=OLD+ls(E,"minimum_linear Small.values")+ls(T,"hallValue hunt")+[Q+"matrix"]
NOSEP=ls(D,"diagonal marked minimal solve layer first")+ls(POL,"choices flags solve")+ls(SP,"spanning")
FLAT=ls(SW,"neighbors row ledger visit more scan register throughHeight solve")+ls(Q,"box")+ls(H,"vertices matrix")+ls(CP,"locateColumn")+ls(AD,"localRow patch byRows")
MATRIX=NOMARKS+NOSEP+ls(SW,"solve visit throughHeight")+ls(D,"table screen unbranched")+ls(H,"matrix vertices")
CHECKONLY=MATRIX+ls(RG,"table space projection")+ls(TP,"opts equations hits quotient policy result")+ls(CP,"solve")+ls(GL,"execute test")+ls(PF,"solve")+ls(Q,"accepts box")
BLIND=CHECKONLY+FLAT+ls(GAP,"mass solve")+ls(IG,"planar binary package checked matchAt letter bits value drops bit boxAt test")+ls(SYN,"onSets onPairs penalty defect form decomposition")+ls(KRY,"Model")
NOPOINTS=[z for z in BLIND if z!=S+"trim"]+WIRE+ls(OB,"view amp base failed success covers legal realizes extension move vary flag notch evaluate marking choices marks sub add plusAt")+ls(SYN,"readout amount rule")+ls(GAP,"boxSet")
NORANK=INDEP+ls(GAP,"mass solve")+ls(SYN,"make rule builds")+ls(IG,"tests checked output")+ls(Q,"exact_degree unbounded")+ls(D,"placement_rows highest_wins")
NOBASIS=NOPOINTS+ls(HK,"column layer rankAt verify contract provider Letters")+ls(OB,"rule program best growTo box")+ls(PK,"certified available tracks")
NOLIST=[z for z in NOBASIS if z!=HK+"Letters"]+ls(HK,"entries pad build trace") + ls(PK,"rule run")+ls(SL,"bank winners thin")
NOPROVIDER=ls(HK,"provider pad build certificate")+ls(PK,"available")+ls(OB,"rule program")
NOEXIST=ls(RT,"rule solve gate indicator essential required erased positiveRows negative allAt reset")
BAN={
    FL+"rule":NOLIST+NOEXIST+ls(FL,"fires possible lost identify"),
    FL+"optimal":NORANK+NOPROVIDER+NOEXIST,
    FL+"richest":NORANK+NOPROVIDER+NOEXIST,
    FL+"binary_records":OLD+ls(E,"minimum_linear Small.values IsCoveringSet IsIrreducibleCoveringSet")+NOEXIST,
    FL+"answer":OLD+ls(E,"minimum_linear Small.values")+NOPROVIDER+NOEXIST,
    PV+"compact":NOLIST,
    PV+"optimal_width":NORANK+NOPROVIDER,
    PV+"implements":NORANK+NOPROVIDER,
    PV+"passes":NOLIST,
    PV+"joint":OLD+ls(E,"minimum_linear Small.values")+ls(HK,"provider pad build certificate")+ls(PK,"available"),
    RT+"rule":NOLIST,
    RT+"marks":NOLIST,
    RT+"payoff":NOLIST,
    RT+"optimal":NORANK+NOPROVIDER,
    RT+"payoff_exact":NORANK+NOPROVIDER,
    RT+"answer":OLD+ls(E,"minimum_linear Small.values")+NOPROVIDER,
    HK+"certificate":NORANK+ls(E,"IsCoveringSet IsIrreducibleCoveringSet"),
    PK+"available":NORANK+ls(E,"IsCoveringSet IsIrreducibleCoveringSet"),
    PK+"rule":NOBASIS,
    PK+"run":NOBASIS,
    PK+"totalPrice":[z for z in NOBASIS if z!=IG+"bits"],
    PK+"reads":NORANK,
    PK+"maximum_exact":NORANK,
    PK+"threshold":NORANK,
    PK+"answer":NORANK,
    PK+"joint":OLD+ls(E,"minimum_linear Small.values"),

    OB+"rule":NOPOINTS,
    OB+"program":NOPOINTS,
    OB+"maximumSum":[n for n in NOPOINTS if n!=IG+"bits"],
    OB+"reads":NORANK,
    OB+"threshold":NORANK,
    OB+"maximum_exact":NORANK,
    OB+"answer":NORANK,
    OB+"all":NORANK,
    OB+"jump":NORANK,
    OB+"returns":OLD+ls(E,"minimum_linear Small.values"),

    SYN+"make":BLIND,
    SYN+"builds":INDEP+ls(IG,"planar binary package")+ls(RG,"table")+ls(GAP,"solve"),
    SYN+"rule":[z for z in BLIND if z!=S+"trim"]+WIRE,
    SYN+"amount":BLIND+WIRE,
    SYN+"threshold":INDEP+ls(IG,"planar binary package")+ls(RG,"table")+ls(GAP,"solve"),
    SYN+"population":INDEP+ls(GAP,"solve"),
    SYN+"through":INDEP+ls(GAP,"solve"),
    SYN+"attained":INDEP+ls(IG,"planar binary package")+ls(RG,"table")+ls(GAP,"solve"),
    SYN+"returns":OLD+ls(E,"minimum_linear Small.values"),

    GAP+"formula":INDEP,
    GAP+"solve":NOMARKS+NOSEP+ls(SW,"solve visit throughHeight")+ls(D,"screen unbranched"),
    GAP+"all":INDEP,
    GAP+"returns":OLD+ls(E,"minimum_linear Small.values"),
    IG+"evidence":CHECKONLY+FLAT+ls(GAP,"mass solve")+ls(IG,"planar binary package checked matchAt letter bits value drops bit"),
    IG+"output":INDEP+ls(IG,"planar binary package package_tests exist_tests")+ls(RG,"table")+ls(GAP,"solve"),
    IG+"certificate":INDEP+ls(GAP,"solve"),
    IG+"all_orders":INDEP+ls(IG,"planar binary package package_tests")+ls(GAP,"solve"),
    IG+"spectrum":INDEP+ls(IG,"planar binary package package_tests")+ls(GAP,"solve"),

    DIAL+"minimum":INDEP+ls(E,"minimum_linear Small.values"),
    DIAL+"vouchers":INDEP+ls(E,"minimum_linear Small.values"),
    DIAL+"depth":INDEP+ls(E,"minimum_linear Small.values"),
    DIAL+"deletion":INDEP+ls(E,"minimum_linear Small.values"),
    CPR+"no_loss":INDEP+ls(PF,"solve"),
    CPR+"returns":OLD+ls(E,"minimum_linear Small.values"),

    PF+"clears":MATRIX+FLAT+ls(CP,"solve")+ls(GL,"execute test")+ls(PF,"representable solve live fit"),
    PF+"verify":INDEP+ls(Q,"exact_degree unbounded")+ls(PF,"necessary produces solve"),
    PF+"exact_pair":INDEP+ls(PF,"solve"),
    PF+"solve":MATRIX+FLAT+ls(CP,"solve")+ls(GL,"execute test")+ls(PF,"representable"),
    GL+"solve":MATRIX+FLAT+ls(CP,"solve")+ls(Y,"dispatch"),
    CP+"solve":MATRIX+[n for n in FLAT if n!=CP+"locateColumn"]+ls(GL,"execute test")+ls(Y,"dispatch"),
    GL+"alternative":INDEP+ls(E,"IsCoveringSet IsIrreducibleCoveringSet")+ls(Q,"exact_degree unbounded"),
    CP+"returns":OLD+ls(E,"minimum_linear Small.values"),
    GL+"returns":OLD+ls(E,"minimum_linear Small.values"),
    PF+"returns":OLD+ls(E,"minimum_linear Small.values"),
    TP+"inspect":CHECKONLY,
    TP+"accept":INDEP+ls(Q,"unbounded exact_degree")+ls(RG,"table")+ls(TP,"realization complete")+ls(SW,"throughHeight solve visit emit")+ls(CP,"solve")+ls(GL,"execute test")+ls(PF,"solve"),
    TP+"catalogue":INDEP+ls(SW,"solve throughHeight")+ls(Q,"unbounded exact_degree"),
    TP+"exact_threshold":INDEP+ls(CP,"solve")+ls(GL,"execute")+ls(PF,"solve"),
    SW+"solve":NOMARKS+NOSEP+ls(H,"matrix vertices")+ls(Q,"accepts reduceCol"),
    SW+"returns":OLD+ls(E,"minimum_linear Small.values"),
    SW+"early_optimum":INDEP,
    SW+"spectrum":INDEP,
    SW+"single":INDEP+NOSEP+ls(SW,"throughHeight solve visit emit response action prediction")+ls(Q,"exact_degree unbounded"),
    SW+"exact_threshold":INDEP,
    SW+"confirms":NOMARKS+NOSEP+ls(SW,"solve visit emit response action")+ls(H,"matrix vertices"),

    SP+"spanning":TABLES+NOSHIFT,
    SP+"spanning_iff":TABLES+NOSHIFT,
    SP+"short_bound":INDEP+ls(J,"initial radical projected_kernel ladder interpolate"),
    SP+"guarantee":INDEP,
    SP+"digits":INDEP+ls(J,"initial radical projected_kernel ladder interpolate"),
    SP+"branch_limit":TABLES+NOSHIFT,

    LEAF+"wrong_prime":INDEP+ls(LEAF,"false_flag")+ls(P,"prices no_price"),
    LEAF+"false_flag":INDEP+ls(LEAF,"five")+ls(P,"prices no_price"),
    POL+"solve":NOMARKS+ls(Q,"accepts reduceCol")+ls(D,"marked hitSets minimal solve screen unbranched")+[Y+"yes"],
    POL+"criterion":INDEP,
    POL+"plain":INDEP,
    POL+"flag":INDEP,
    POL+"returns":OLD+ls(E,"minimum_linear Small.values"),
    J+"both":INDEP,
    J+"number":INDEP,
    J+"joint":TABLES+ls(J,"Placed sample symbol decode writePoint rowRead Fits initial Known")+
        ls(H,"marks rotate letter")+ls(Q,"Hittable columns certificate delta"),
    J+"joint_iff":INDEP,
    J+"determined":INDEP,
    J+"decode":INDEP,

    D+"solve":NOMARKS+ls(Q,"accepts reduceCol")+ls(D,"screen unbranched")+[Y+"yes"],
    D+"unbranched":NOMARKS+ls(D,"marked hitSets minimal solve"),
    D+"returns":OLD+ls(E,"minimum_linear Small.values"),
    D+"unbranched_exact":OLD+ls(E,"minimum_linear Small.values"),
    D+"spectrum":INDEP,
    D+"minimal_iff":INDEP,
    D+"screen_iff":INDEP,
    P+"prices":INDEP,
    P+"plain_insufficient":INDEP,
    P+"exact_minimum":INDEP+[E+"Small.pool23"],
    P+"exact_six":INDEP+ls(E,"Small.pair23 Small.wall23 Small.irr6 Small.first_critical")+\
            ls(P,"exact_minimum prices")+ls(D,"screen_sound minimal_iff"),
    Q+"solve":TABLES+ls(V,"parts traces Fits ask")+ls(Z,"query combine fight seek")+
        ls(Q,"matrix rejects available rejectAt marks Hittable columns certificate parse delta space")+
        ls(H,"rotate project letter marks available"),
    Q+"returns":OLD+ls(E,"minimum_linear Small.values"),
    H+"whole":OLD+ls(E,"minimum_linear Small.values")+ls(T,"hallValue hunt")+[Q+"matrix"],
    H+"irreducible":OLD+ls(E,"minimum_linear Small.values")+ls(T,"hallValue hunt")+[Q+"matrix"],

    B+"solve":TABLES+ls(V,"parts traces Fits ask"),
    Z+"solve":TABLES+[V+"ask"],
    B+"returns":OLD+ls(E,"minimum_linear Small.values"),
    Z+"returns":OLD+ls(E,"minimum_linear Small.values"),
    B+"savings":OLD+ls(E,"Small.values")+["Count1189.primeLimit"],
    Z+"logarithmic":OLD+ls(E,"Small.values")+["Count1189.primeLimit"],
    R+"second_order":OLD+ls(E,"minimum_linear Small.values")+ls(T,"hallValue hunt")+[F+"i"],
    R+"refined_estimate":OLD+ls(E,"minimum_linear Small.values")+ls(T,"hallValue hunt")+[F+"i"],
    Y+"evaluate":NONLOCAL,
    Y+"denies":NONLOCAL+ls(Y,"assess evaluate")+ls(T,"promote climb"),
    Y+"answers":OLD+[E+"minimum_linear",E+"Small.values"],
    **{INC+j:OLD+ls(E,"minimum_linear Small.values IsCoveringSet IsIrreducibleCoveringSet")
        for j in "all_choices transfer with_copies copies_core".split()},
    INC+"peel":ls(INC,"Full Core Win")+ls(E,"IsIrreducibleCoveringSet IsCoveringSet"),

    CC+"exactList":OLD+ls(E,"irreducibleCount catalogue IsCoveringSet IsIrreducibleCoveringSet")+
           ls(T,"generators hallValue")+ls(G,"portfolio pivots table minimum"),
    CC+"exact_count":OLD+ls(E,"catalogue erdos_1189_count"),
    CC+"mass_exact":OLD+ls(E,"catalogue formulaReciprocal"),
    CC+"heights_eq":OLD+ls(E,"catalogue"),
    A: OLD+[CC+"exactList",W+"packet"]+ls(E,"catalogue IsCoveringSet IsIrreducibleCoveringSet")+
       ls(T,"top basis edges solve") + ls(G,"portfolio pivots table minimum") + ["Nat.find"],
    IMPORTANT[0]:OLD+[F+"i",F+"iii",E+"minimum_linear",E+"Small.values"]+
                     ls(T,"hunt solve top at_top"),
    T+"hunt":OLD+ls(E,"catalogue IsCoveringSet IsIrreducibleCoveringSet")+ls(G,"portfolio pivots table minimum"),
    T+"byMass":OLD+ls(E,"catalogue IsCoveringSet IsIrreducibleCoveringSet"),
    T+"byMass_exact":OLD+ls(E,"catalogue formulaReciprocal"),
    IMPORTANT[1]:OLD+[F+"ii",F+"iii"],
    E+"minimum_theta":OLD+["Count1189.primeLimit","Count1189.asymptotic"],
    IMPORTANT[2]:OLD+["Count1189.asymptotic"]}

DN=E+"Dense."
DC=DN+"Dc.Data."
DM=DN+"GridMass."
SH=E+"Shell."
HU=SH+"Hull."
ARITH=ls(HU,"power_cap necessary one_int one_nat completes forced mandatory extra_in extra_out "
    "sufficient adjoin seats_card in_seats")+ls(E,"prime_multiplicity power_bound simpson Low.at_row")
MASS=ls(DN,"abundant smooth_limit band_limit first_estimate")+ls(DM,"reserve_pairs thin grid_bound "
    "limiting_bound residual_mass average_bound charge_row first_lone occupied_lt avg_missing avg_one_lower")
ESSENTIAL=ls(DC,"Sound.critical Sound.needs Sound.can Sound.occupied Sound.avoid Sound.aim_small "
    "Sound.aim_big Sound.big_rigid Sound.signals Signals.capture Stage.target Stage.tables_full "
    "Stage.wire_full Stage.shared_full Stage.trim_exact Sound.marker_plan Sound.wire_can Sound.own_can")+\
    ls(DN,"Dc.Test.simultaneous Dc.cycle_exact")
REALIZE=ls(DN,"realize_window fieldSupply choose_targets CanGrow.equip CanGrow.window CanGrow.room "
    "supplyB supplyGA dense_inputs dense_realize dense_tags dense_markers Dl.Setup.irreducible "
    "Dl.Setup.cover Dl.Setup.saturation Dl.tiny_phi cap_limit caps_limit type_cap_limit ratio_limit "
    "Rig.Window.build Rig.Window.lower_price Rig.Window.upper_price Rig.Ready.fill Rig.Ready.vary "
    "Rig.Active.build Rig.Active.sound Layout.Applied.merge prefix_identify load_bound "
    "two_products fill_products fill_interval nearly_fill")
DENSE=MASS+ESSENTIAL+REALIZE+[DN+"saturation"]
LIMIT=ls(DN,"minimum_limit answer_ratio Saturation.cover answer_least smooth_contains")+[E+"power_bound",A,F+"ii"]
STACK=ls(B,"chargeTree_le zone_sum zones_disjoint carve_disjoint")
MUST.update({
    DN+"asymptotic_minimum":DENSE+LIMIT,
    DN+"minimizers_dense":DENSE+LIMIT+ls(DN,"all_minimizers minimum_missing minimum_gap"),
    DN+"saturation":ESSENTIAL+MASS+REALIZE,
    SH+"solve":ls(SH,"walk askAt")+ls(HU,"read box stockAt price")+ls(B,"survey zones carve evades")+ls(Y,"witness yes dispatch walk")+STREAM,
    SH+"returns":ls(SH,"step_ok walk_ok sufficient")+ls(HU,"read_ok lower covers necessary power_cap")+ls(B,"survey_sound "
        "survey_complete carve_sound carve_complete pivot_exists pivot_valid")+ROUTE+[F+"ii",E+"sharp_maximum"],
    SH+"subexponential":ls(SH,"expense_le pay_le queries rate_limit tilt finite total_le "
        "count_le only_big height_term pooling small_rate")+STACK+ls(DN,"asymptotic_minimum minimum_gap")+DENSE,
    SH+"savings":ls(SH,"metered expense_le pay_le ceiling")+ls(HU,"fees bill stock_iff")+STACK+ls(Z,"log_saving one_budget meter_finite charged_bound instances")+
        [E+"pointwise_linear",G+"cut_saving",G+"few_bad"]})
INDEPENDENT=OLD+ls(E,"minimum_linear Small.values")+[F+"i","Count1189.primeLimit","Count1189.asymptotic"]
BAN.update({
    DN+"asymptotic_minimum":INDEPENDENT,
    DN+"minimizers_dense":INDEPENDENT,
    DN+"saturation":INDEPENDENT+[A,F+"ii",T+"hallValue",E+"sharp_maximum"],
    SH+"solve":TABLES+ls(V,"parts traces Fits ask")+ls(DN,"saturation asymptotic_minimum smooth")+[A,B+"solve"],
    SH+"returns":INDEPENDENT+[DN+"saturation"],
    SH+"subexponential":INDEPENDENT,
    SH+"savings":OLD+[E+"Small.values","Count1189.primeLimit",DN+"saturation"]})
for n in [IMPORTANT[0],B+"solve",B+"savings",F+"ii",E+"minimum_theta"]:
    if n in MUST:
        BAN[n]=BAN.get(n,[])+ls(DN,"saturation asymptotic_minimum")+ls(SH,"subexponential returns")

SMALL=ls(SH,"short_exists example_ok omitted pools_grow keep_big small_answer to_child rare_only rare_count "
    "rank_drop tail_bound rare_le bank_step size_drop bank_le amortized fresh_le small_in_pool "
    "run_eq cached_eq new_eq static_ask static_box bound_shift small_deficit pooling")+STACK+ARITH+\
    ls(HU,"stock_iff stock_eq exact_labels price_iff stockAt")+ls(B,"pivot_valid carve_sound")+ls(V,"ask_info")+ls(Z,"query_eq")+ls(DN,"minimum_missing missing_limit")+DENSE
MUST.update({
    SH+"run":ls(SH,"cached fresh newAt queries")+[B+"chargeTree"]+MUST[SH+"solve"][1:],
    SH+"cached_returns":ls(SH,"returns run_eq cached_eq new_eq static_ask static_box")+MUST[SH+"returns"],
    SH+"beats_subsets":ls(SH,"shift_step")+SMALL,
    SH+"beats_scaled":ls(SH,"beats_subsets shift_step shifted_scale")+SMALL})
BAN.update({
    SH+"run":BAN[SH+"solve"]+ls(SH,"exampleFor avoids Short stock bank beats_scaled"),
    SH+"cached_returns":BAN[SH+"returns"]+ls(SH,"exampleFor avoids Short stock bank beats_scaled"),
    SH+"beats_subsets":INDEPENDENT+ls(SH,"subexponential savings"),
    SH+"beats_scaled":INDEPENDENT+ls(SH,"subexponential savings")})

MUST.update({
    HU+"stock_iff":ARITH+ls(HU,"stockAt stock_eq price_iff exact_labels"),
    HU+"first_use":ARITH+ls(HU,"price_iff heightsAt exact_labels"),
    HU+"fixed_point":ARITH+ls(HU,"attainable price_iff"),
    SH+"exact_stock":ARITH+ls(HU,"stock_eq price_iff")+ls(G,"whole_cost cap_mem uniform_cost")+
        [E+"pointwise_linear",E+"minimum_linear"],
    SH+"actual_saving":MUST[SH+"beats_subsets"]+ls(SH,"exact_stock beats_subsets")+
        ls(G,"whole_cost cap_mem uniform_cost")+[E+"pointwise_linear",E+"minimum_linear"]})
for n in ls(HU,"first_use fixed_point stock_iff"):
    BAN[n]=INDEPENDENT+ls(DN,"saturation asymptotic_minimum")+[A,F+"ii",Z+"query",E+"sharp_maximum"]
for n in ls(SH,"run solve"):
    BAN[n]+=ls(HU,"sufficient first_use necessary exact_labels labels Fits")
BAN[SH+"exact_stock"]=OLD+ls(DN,"saturation asymptotic_minimum")+ls(SH,"run")
# Only the comparison with labels occurring at o(k) rows also uses
# the independent two-group O(k) bound, through exact_stock.
BAN[SH+"actual_saving"]=[name for name in BAN[SH+"beats_subsets"] if name!=E+"minimum_linear"]

# Finite fixed-list evaluator and its costs. Keep semantic witnesses, the
# enclosing walks for costing, and the algorithm in separate controls.
FX=E+"Fixed."
def fx(s):return ls(FX,s)
START=fx("Fp.countedLoop Fp.countedAttempt Fp.countedTree Fp.charged "
    "safeScan ready onSide guardedFlags guardedCenters safeMarks guarded "
    "Fm.available Fm.rest Fm.cost separated centerKeys pieces block tag factor earlier "
    "forkAnswers splitAnswers sideAnswers parts allMarks cube answers kept probes "
    "node fall removable front edge cutoff")+ls(HU,"stockAt price")+ls(Y,"dispatch yes walk augment edge best")
FRESH=fx("safe_ok safe_eq ready_iff guarded_eq guarded_part guarded_complete mem_safeMarks "
    "mem_guarded valMarks_eq Fm.valid_insert separate_total Fn.improve Fn.bypass "
    "Fn.mark_smaller dichotomy fork_complete fork_sound split_complete split_sound scan_ok "
    "scan_iff scanOn_iff totalAnswer_period totalAnswer_iff")
WALK=fx("recorded Fp.countedLoop_eq Fp.countedAttempt_eq Fp.countedTree_eq Fp.same_zones "
    "Fp.charged_eq Fp.stop_equal loop_ok attempt_ok done_at birth tree_complete tree_sound "
    "node_some node_found first_probe fall_spec")+ls(B,"carve_sound carve_complete pivot_exists pivot_valid")\
    +ls(HU,"covers necessary power_cap stock_eq price_iff")+ls(E,"irreducible_iff_deletions sharp_maximum")
PAID=fx("fixed_bill debit_run debit_loop cost_root debit_tree node_size fall_size strong_child "
    "small_step wide_child carve_lower fund_step Fc.cost_bound Fc.split Fc.regular_le "
    "Fc.exceptions_le Fc.weighted fund_small Fc.fund_bound Fc.cubic Fc.tall_small Fc.decay")\
    +ls(B,"zone_sum zones_disjoint carve_disjoint")+ls(SH,"keep_big short_exists example_ok "
    "small_deficit pools_grow small_in_pool shift_step")+ls(DN,"missing_limit")+DENSE
FPAY=fx("matching_and_scans matching_bill Fp.loop_pay Fp.root_pay Fp.tree_pay Fp.credit_root "
    "Fp.zones_pay Fp.charged_pay Fp.pay_split Fp.strong_erase Fp.policy_node")
FHIGH=fx("high_small Fg.near Fg.exceptional Fg.rank_mono upper_tail tail_split "
    "heavy_bound unusual_bill unusual_root unusual_node outline_high Fj.high_lines "
    "Fj.lines_card regular_card threshold_small cutoff_small")
FLOW=fx("lower_ranks low_bound Fk.pointed_card Fk.in_pointed Fk.short_prefix Fk.front_card "
    "low_small Fi.scale_choose Fi.prefix_pay Fi.block_pay Fi.slack_small")
FMED=fx("middle_ranks mid_small middle_overhead shifted_gain gain_many choose_between")
FSUPPORT=fx("safe_subset safe_foot centers_exist Fm.generate_nonempty Visit.supports "
    "singles prefixes footprint_subset Fj.traced_subset Fj.forks_subset Fj.zone_subset "
    "support_source fixed_inside tree_inside node_inside")
FBITS=fx("safe_le passes visit_saving effort_bound total_load tracedScan_card Walk.centers_card "
    "Walk.forks_card visits_with_indices center_saving batch_saving error_bound exception_bound "
    "no_divisor_bound global_pieces_le block_card_le short_unique center_patterns edge_pow "
    "fork_saving part_rate final_range fixed_saving")+ls(G,"few_bad cut_saving")+[Z+"log_saving"]
MUST.update({
    FX+"value":START+fx("execute")+[Y+"height"],
    FX+"execute":START,
    FX+"safeScan":fx("guardedCenters safeMarks guarded Fm.available separated Fm.cost ready "
        "guardedFlags onSide forkAnswers splitAnswers sideAnswers cube"),
    FX+"safe_ok":FRESH[1:],
    FX+"optimum":START+FRESH+WALK,
    FX+"threshold_iff":START+WALK+FRESH+fx("optimum value_iff value no_answer")+[E+"admissible_size"],
    FX+"value_fc":fx("optimum value_iff value")+[DN+"answer_least",F+"ii",A]+CORE,
    FX+"joint_saving":START+FPAY+PAID+fx("safe_eq matchingRun_eq"),
    FX+"safe_saving":fx("run_same safe_eq fixed_saving")+PAID,
    FX+"fixed_actual":fx("fixed_saving")+ls(SH,"exact_stock")+PAID,
    FX+"fixed_scaled":fx("fixed_saving")+ls(SH,"shifted_scale")+PAID,
    FX+"uniform_saving":FLOW+FMED+FHIGH+PAID,
    FX+"safe_uniform":fx("uniform_saving support_total outline_card outline_cubic")+FSUPPORT+FLOW+FMED+FHIGH+PAID,
    FX+"safe_top":fx("top_saving")+FSUPPORT+FHIGH,
    FX+"safe_subexponential":fx("safe_subset safe_foot support_subexponential support_total mid_subexponential pool_subexponential"),
    FX+"flag_mask":fx("wins_viable ready_wins ready_iff guarded_eq viable"),
    FX+"masks_saving":fx("at_risk failed_front tree_front node_front high_small regular_card regular_mem")+ls(SH,"short_exists"),
    FX+"hit_saving":fx("no_double separated_hits pair_gap_strong Fo.double_mem Fo.loss Fo.height_upper fixed_inside trial final_range"),
    FX+"safe_visits":FBITS+PAID,
    FX+"literal_cost":fx("center_lower fixed_charged tree_charged fixed_returns")+[G+"raw_assignments"],
    FX+"safe_literal":fx("fixed_charged tree_charged fixed_returns Fr.literal Fr.quota_eventually "
        "Fr.billed Fr.band_product Fr.guarded_band Fr.separated_band Fr.band_card mem_safeMarks "
        "mem_guarded")+[G+"raw_assignments"]})
NOT_INPUTS=CHECKONLY+ls(DN,"saturation asymptotic_minimum smooth")+ls(HU,"sufficient first_use necessary exact_labels labels Fits")\
    +ls(SH,"run stock Short exampleFor")+[A,F+"ii",B+"solve"]+fx("centerAnswers errors batch letters slips "
    "valMarks Fm.generate Fm.spent viable maskBound finalStock Fc.regular Fc.exception cap fund "
    "possible heavy safeSupports safeEffort fixedRun scan scanOn totalAnswer strong Fp.credit")
for n in fx("execute value safeScan"):
    BAN[n]=NOT_INPUTS
for n in fx("safe_ok optimum threshold_iff"):
    BAN[n]=INDEPENDENT+ls(DN,"saturation answer_least asymptotic_minimum")+[A,F+"ii",T+"hallValue",SH+"run",Z+"query"]
for n in fx("value_fc joint_saving safe_saving fixed_scaled uniform_saving safe_uniform safe_top "
        "safe_subexponential flag_mask masks_saving hit_saving safe_visits literal_cost safe_literal"):
    BAN[n]=INDEPENDENT
BAN[FX+"fixed_actual"]=OLD+[E+"Small.values",F+"i","Count1189.asymptotic"]

# The runnable rule and the proof relating its exact output to the counted rule.
PROGRAM=fx("Gc.test Gc.vote Gc.centered Gc.keys Gc.mark Gc.clear Gc.routed Gc.roles Gc.divide "
    "Gc.join Gc.rows Gc.choose Gc.side Gc.options Gc.toward "
    "Ga.score Ga.sweep Ga.seek Ga.second Fm.available Fm.rest Fm.cost probes "
    "pieces block tag factor earlier Gb.stream Gb.atHeight Gb.select Gb.explore Gb.dive "
    "node fall removable front edge cutoff")+ls(HU,"stockAt price")+ls(Y,"yes walk augment edge best")
REFINE=fx("Gc.test_eq Gc.vote_iff Gc.mem_vote Gc.centered_eq Gc.keys_eq Gc.mark_eq Gc.clear_eq "
    "Gc.routed_ok Gc.routed_full Gc.mem_routed Gc.mem_join Gc.roles_eq Gc.mem_divide "
    "Gc.side_full Gc.side_ok Gc.mem_side Gc.rows_eq Gc.choose_eq Gc.zones "
    "Ga.score_eq Ga.mem_sweep Ga.step Ga.mem_sorted Ga.mem_seek Ga.mem_second "
    "separate_total dichotomy center_batch guarded_eq ready_iff")
REDUCE=fx("Gc.run_eq Gb.stream_eq Gb.atHeight_eq Gb.explore_eq Gb.dive_eq Gb.best_union Gb.best_restrict Gb.mem_best Gb.key_read")
MUST.update({
    FX+"Gc.run":PROGRAM,
    FX+"Gc.minimum":PROGRAM+fx("Gc.run")+[Y+"height"],
    FX+"Gc.test_ok":REFINE+FRESH,
    FX+"Gc.run_eq":REFINE+REDUCE[1:]+PROGRAM+START,
    FX+"Gc.returns":REDUCE+REFINE+WALK+fx("optimum"),
    FX+"Gc.minimum_iff":REDUCE+REFINE+WALK+fx("Gc.minimum_eq optimum value_iff"),
    FX+"Gc.minimum_fc":REDUCE+REFINE+fx("Gc.minimum_eq value_fc")+[A,F+"ii"]})
for n in fx("Gc.run Gc.minimum"):
    BAN[n]=NOT_INPUTS+fx("execute value Fp.countedLoop Fp.countedTree Fp.charged safeScan ready "
        "guardedCenters safeMarks guarded centerKeys forkAnswers splitAnswers sideAnswers "
        "parts allMarks cube answers kept Gc.zone")
for n in fx("Gc.test_ok Gc.run_eq Gc.returns Gc.minimum_iff"):
    BAN[n]=BAN[FX+"optimum"]
BAN[FX+"Gc.minimum_fc"]=INDEPENDENT

# Exact rule compared against simultaneous multiplicity survivors.
SV=E+"Sieved."
def sv(s):return ls(SV,s)
SCORE=sv("climb trial starts entry shrinkTo kernel admitted gather visit branch pivots Ja.required Ja.users Ja.ties")\
    +ls(PF,"peel prune")+fx("Gb.select Gc.test Gc.vote Gc.mark Gc.divide Gc.choose Gc.routed Gc.join "
    "Ga.score Ga.seek node fall front edge cutoff")+ls(HU,"stockAt price")+[Y+"best"]
SVRIGHT=sv("climb_ok trial_ok trial_full start_choose visit_full visit_ok gather_some gather_exists "
    "fork_choose valid_shrink preserve start_good fork_good pivots_eq Ja.keep Ja.excluded")+ls(PF,"inside_irreducible interval monotone")\
    +fx("node_some node_found first_probe fall_spec Gc.test_ok")+REFINE+[E+"sharp_maximum"]
SVBILL=sv("search_bound search_fee volume_cost weight_sum climb_fee trial_fee visit_fee node_weight "
    "pivots_bound Ja.tied_count Ja.first Ja.ordinary_count Ja.ordinary extra_weight start_sum shelf_sum fork_sum start_disjoint fork_disjoint fork_count gather_pay")\
    +fx("small_step node_size Fo.height_upper final_range")+ls(SH,"short_exists small_deficit")\
    +ls(DN,"missing_limit saturation")
SVRANK=sv("charged_pay He.lifted He.encoded He.gain He.restore He.encode_inj "
    "Stable.union room_final stable_stock Stable.protect Room layers level layers_pay Hc.totals "
    "Hc.half down Hc.enough Hc.incidence level_small tall_small Hd.edge_pay Hd.decay "
    "base_small Hd.free Hd.headroom")+ls(G,"whole_cost")
SVLIVE=sv("live_compare Hf.project_le Hf.retain Hf.recover Hf.append_le Hf.bounded Hf.shifted_room "
    "layers_size Hc.half down Hc.incidence live")
MUST.update({
    SV+"search":SCORE,
    SV+"minimum":SCORE+sv("search")+[Y+"height"],
    SV+"returns":SCORE+SVRIGHT,
    SV+"threshold":SVRIGHT+sv("search returns minimum_iff"),
    SV+"minimum_fc":SVRIGHT+sv("returns minimum_iff")+[A,F+"ii"],
    SV+"stable_saving":SCORE+SVBILL+SVRANK,
    SV+"live_saving":SCORE+SVBILL+SVRANK+SVLIVE+sv("stable_saving")})
for n in sv("search minimum"):
    BAN[n]=BAN[FX+"Gc.run"]+sv("Stable level layers live Room interior Good charged weight credit above shelf")\
        +fx("Gb.stream Gb.dive")+[Y+"yes",V+"band"]
for n in sv("returns threshold"):
    BAN[n]=BAN[FX+"optimum"]+sv("live level layers weight")
BAN[SV+"minimum_fc"]=INDEPENDENT+fx("value joint_saving optimum Gc.run")
for n in sv("stable_saving live_saving"):
    # The small protected set uses the global two-group bound through room_final.
    MUST[n]+=ls(E,"minimum_linear pointwise_linear")+LINE
    BAN[n]=[a for a in INDEPENDENT if a!=E+"minimum_linear"]+fx("value joint_saving optimum Gc.run")


# The contracted scanner enumerates only the predicted small products.
RP=E+"Rapid."
def rp(s):return ls(RP,s)
IRUN=rp("shortcut reduce first number Ib.candidates Ib.users Ib.contract Ib.merged "
    "leaf allowed mass tally repeated sites texts marks palette origin anchor gaps Ic.words Ic.code Ic.read") + \
    ls(INC,"labels")+ls(E,"support period")+fx("kept probes")
IPROOF=rp("test_eq shortcut_iff reduce_exact Ib.contract_win Ib.spare_win "
    "leaf_exact allowed_sub tally_iff deficit_check normalize anchor_unique swapped extend legal "
    "gaps_eq Ic.image_eq Ic.code_inj same_missing")+ls(INC,"words_iff with_copies seats_needed "
    "merge_all one_digit compressed pack_win unpack_win")+fx("Gc.test_ok")
MUST.update({
    RP+"search":SCORE+IRUN+rp("test"),
    RP+"minimum":SCORE+IRUN+rp("search test")+[Y+"height"],
    RP+"test_eq":IRUN+IPROOF[1:]+REFINE,
    RP+"search_eq":SCORE+IRUN+IPROOF+rp("search")+sv("search"),
    RP+"returns":IPROOF+SVRIGHT+rp("search_eq")+sv("returns"),
    RP+"minimum_iff":IPROOF+SVRIGHT+rp("search_eq")+sv("minimum_iff"),
    RP+"minimum_fc":IPROOF+SVRIGHT+rp("search_eq")+sv("minimum_fc")+[A,F+"ii"],
    RP+"allowed_bound":rp("allowed mass texts sites Ic.words_card palette")})
for n in rp("search minimum"):
    BAN[n]=[a for a in BAN[SV+"search"] if a!=FX+"kept"]+ls(INC,
        "Win Core blanks deficit possibilities pack collapse")+sv("search minimum forks")
for n in rp("returns search_eq minimum_iff test_eq"):
    BAN[n]=BAN[SV+"returns"]
BAN[RP+"minimum_fc"]=BAN[SV+"minimum_fc"]
BAN[RP+"allowed_bound"]=INDEPENDENT+ls(INC,"Win Core blanks deficit")

# Reuse the full upper endpoint's independent deletion flags before
# constructing any child. Denials are a proof-side interpretation.
PR=SV+"Pruned."
def pr(s):return ls(PR,s)
JRUN=[a for a in SCORE if a not in sv("climb trial gather visit")+fx("node")]+IRUN+rp("test")\
    +pr("go runAt travel gather2 gate")
JRIGHT=pr("search_le go_le run_le travel_le gather2_le gather2_first kept_gap kept_answer kept_spec suitable kernel_win gate_eq")\
    +sv("visit_ok fork_good pivots_eq")+IPROOF
JBILL=pr("failed_bound total_miss go_miss run_miss travel_miss child_miss miss_eq kept_spec suitable "
    "gate_eq kernel_win gather2_count toll")+sv("negligible_failed fork_sum start_sum shelf_sum "
    "fork_disjoint fork_count start_disjoint live_compare room_final layers_size Hd.headroom Hd.free "
    "down level_small live")+ls(SH,"small_deficit")+fx("final_range Fo.height_upper")
MUST.update({
    PR+"search":JRUN,
    PR+"minimum":JRUN+pr("search")+[Y+"height"],
    PR+"search_le":JRUN+JRIGHT[1:]+sv("search"),
    PR+"returns":JRUN+JRIGHT+SVRIGHT+sv("returns"),
    PR+"minimum_iff":JRUN+JRIGHT+SVRIGHT+sv("minimum_iff"),
    PR+"threshold":JRUN+JRIGHT+SVRIGHT+sv("threshold"),
    PR+"minimum_fc":JRUN+JRIGHT+SVRIGHT+sv("minimum_fc")+[A,F+"ii"],
    PR+"stable_saving":JRUN+JRIGHT+MUST[SV+"stable_saving"]+sv("stable_saving"),
    PR+"live_saving":JRUN+JRIGHT+MUST[SV+"live_saving"]+sv("live_saving"),
    PR+"gate_count":pr("gate gate_eq miss_eq fall_negative fall_clean denials_add denials_singleton denials")+
        fx("fall front node front_lt"),
    PR+"failed_saving":JRUN+JBILL+IPROOF+LINE})
for n in pr("search minimum"):
    BAN[n]=BAN[RP+"search"]+sv("visit trial climb gather")+fx("node")+pr("denials toll kept")
for n in pr("returns threshold search_le minimum_iff gate_count"):
    BAN[n]=BAN[SV+"returns"]
BAN[PR+"minimum_fc"]=BAN[SV+"minimum_fc"]
for n in pr("stable_saving live_saving failed_saving"):
    BAN[n]=BAN[SV+"live_saving"]

# Arithmetic instances must not use a proof of a winning set, or even
# the Bertrand bound. Their prime witness is a finite list lookup with
# a prime default. Correctness at the stated size still uses Bertrand.
MUST[POL+"prime_fact"]=[POL+"prime"]
MUST[SW+"sized"]=[SW+"characteristic",POL+"prime_fact",POL+"prime"]
for n in (POL+"prime_fact",SW+"sized"):
    BAN[n]=NONLOCAL+[POL+"prime_box",POL+"prime_spec",SW+"sizes"]

# The finite strengthening for two anchors is audited separately from
# the arithmetic used for the main asymptotic. It uses saturation of
# the old controls, without assuming necessity for the old plan.
ANCH=DC+"Sound.anchor_critical"
MUST[ANCH]=ls(DC,"anchorPlan anchorRows SeesAll PairGrid Sound.pairGrid recode "
    "PairGrid.encode Sound.decode transcribe model model_fst Admissible.model "
    "Sound.wire_transfer Sound.model_covers RigidWord Sound.force_anchors "
    "Sound.anchor_needs Sound.anchor_can Sound.can Sound.binary Stage.induct "
    "Stage.fullLocked Stage.triangle Signals.capture")+ls(DN,"Dc.add_missing Dc.cycle_pair")
BAN[ANCH]=ls(DC,"Sound.needs Sound.critical")+ls(DN,"asymptotic_minimum minimizers_dense")+OLD

# A second scale argument. The finite selector, arithmetic and fit
# do not need an optimizer or a limit theorem for the optimum.
KC=DN+"Kc."
KL=DN+"Kl."
KM=DN+"Km."
KZ=SV+"Rate."
KX=SV+"Exterior."
KS=SV+"Logarithmic."
SELECT=ls(KC,"Sound Sound.can Sound.needs Sound.book Checks.full Assigned.main_full "
    "Assigned.panel Checks.shared Probe.sharp Probe.force Sound.install "
    "Grid.virtual_cover Sound.terminal_can Common.unique Panel.fill")
TAGS=ls(KL,"lower_supply Ready.transfer Ready.irreducible Ready.saturation Ready.project "
    "Ready.complete middle_options later_options reserve_supply uniform_gain tags_supply "
    "reading_loss batch_mass batch_omit avoiding_bound weighted_rounding distinguished")
WINDOW=ls(KM,"deck_exists mesh_small tail_small Large.window Large.family Large.axis "
    "Large.cap_error Large.band_error power_error Large.selected Large.retain")
FIT=ls(DN,"Ka.reaches Ka.fit Ka.join Rig.SetUp.choose Rig.SetUp.lower_price Rig.SetUp.upper_price "
    "Rig.SetUp.vary Rig.Placed.realize Rig.Placed.locate Rig.Running.pay "
    "Ka.Located.bill Ka.enough Layout.Taken.merge Layout.Taken.read Layout.Taken.seen "
    "Ka.shelf_low fill_products fill_interval nearly_fill")+ls(KM,"supply")+ls(KL,"inputs")+ls(KC,"Sound.critical")
CURVE=ls(KM,"error_bounds bracket choose_height overlap log_upper smooth_upper transfer")+[KZ+"realize"]
MARGIN=ls(KS,"weight rho_le shift shifts paid stable")+ls(SV,"down level stable_saving")
WIN=MARGIN+ls(KS,"winning")+ls(SV,"live_compare live")
SCALE=ls(KX,"inserted comparator stretch_price stretch_stable pad small_span box")+ls(SV,"He.encode_inj He.restore down layers_size")
MUST.update({
    KC+"Sound.critical":SELECT,
    KL+"inputs":TAGS,
    KM+"supply":WINDOW,
    KZ+"realize":FIT+SELECT+TAGS+WINDOW,
    KZ+"rate":CURVE+FIT+[KS+"rho_le",DN+"answer_least",A,F+"ii"],
    KZ+"stable":MARGIN+CURVE+[SV+"search"],
    KZ+"winning":WIN+CURVE+[SV+"search"],
    KZ+"pruned":WIN+CURVE+ls(PR,"search_le search")+[KS+"pruned"],
    KX+"rare":SCALE,
    KZ+"exterior":WIN+CURVE+SCALE+ls(KX,"rare special_bound negligible charged special")
        +ls(KZ,"budget winning")+ls(SV,"search negligible_failed layers_size Hd.free")})
PNOFIRST=INDEPENDENT+ls(DN,"saturation asymptotic_minimum minimizers_dense")+ls(DC,"Sound.critical Sound.anchor_critical")
for n in (KC+"Sound.critical", KL+"inputs", KM+"supply", KZ+"realize"):
    BAN[n]=PNOFIRST+[A,F+"ii",E+"sharp_maximum",SV+"search",PR+"search"]
BAN[KZ+"rate"]=PNOFIRST+ls(SV,"search live stable_saving")+ls(PR,"search")+[KX+"rare"]
for n in (KZ+"stable", KZ+"winning", KZ+"pruned", KX+"rare", KZ+"exterior"):
    BAN[n]=BAN[SV+"live_saving"]
for n in (SV+"minimum", SV+"search", PR+"minimum", PR+"search", PR+"returns",
          PR+"minimum_iff", PR+"minimum_fc", DN+"asymptotic_minimum", DN+"saturation",
          IMPORTANT[0], A):
    BAN[n]=BAN[n]+ls(KZ,"rate realize exterior")+ls(KX,"exceptional pad")+ls(KM,"supply transfer")+[KC+"Sound.critical"]

# A single search returning the witness and all three charges.
LM=SV+"Meter."
LO=LM+"Outer."
LT=LM+"Route."
LS=LM+"Symmetry."
LP=LM+"Spare."
def lm(s):return ls(LM,s)
INNER=lm("vote centered arm labels mark score choose gather rows")+ls(LT,"routed roles divide join pair side")+\
    fx("Gc.options Gc.clear Gc.toward Fm.rest Fm.available Ga.score Ga.seek Ga.sweep")
WALKALL=INNER+lm("test")+ls(LO,"search go runAt gather3 travel gate fall")+sv("starts entry kernel branch pivots Ja.ties")+\
    fx("removable front edge Gb.select")+ls(HU,"stockAt price")+[Y+"best"]
AGREE=lm("test_votes vote_votes centered_votes mark_votes gather_votes choose_votes rows_votes")+\
    ls(LT,"routed_votes roles_votes divide_votes join_votes pair_votes side_votes")+\
    ls(LO,"search_eq go_eq runAt_eq travel_eq gather3_first gate_eq fall_eq")+[RP+"test_eq"]
UPPER=lm("scaled_total scaled_visits test_scale single_scale test_bound vote_bound outer_scaled outer_count "
    "centered_cost key_charge mark_cost gather_cost rows_cost")+ls(LO,"search_bound go_bound runAt_bound travel_bound "
    "gather3_bound gate_bound gate_cost fall_cost")+ls(LT,"routed_cost piece_cost cut_cost roles_cost "
    "roles_count divide_count join_cost pair_cost side_cost")+fx("visits_saving")+[G+"small_period"]+pr("stable_saving")
LOWER=lm("returns test_leaf centered_leaf mark_leaf key_leaf")+ls(LO,"search_visited")+fx("Fr.band_product Fr.quota_eventually")
GAPS=ls(LP,"linear_bill rare moment Lh.lcm_sum fee_total Lh.square_tail power_crosses leftSmall_bound "
    "highFee_bound largeBase_bound one_budget free_count prior_gap product_bound grow extend_mem")
IMAGES=ls(LS,"representatives images_le code_inj index_lt index_match same_digit propagated")
SAVING=lm("saving total search")+UPPER+WALKALL
COMPARISON=SAVING+GAPS+IMAGES+ls(LS,"factorial_bound generator_cost Generates Moves Action")
MUST.update({
    LM+"test":INNER,LM+"search":WALKALL,LM+"total":WALKALL+lm("search"),
    LM+"minimum":WALKALL+lm("search")+[Y+"height"],
    LM+"same":WALKALL+AGREE+pr("search"),
    LM+"returns":AGREE+lm("same search")+pr("returns"),
    LM+"minimum_iff":AGREE+lm("same minimum")+pr("minimum_iff"),
    LM+"minimum_fc":AGREE+lm("same minimum")+pr("minimum_fc")+[A,F+"ii"],
    LM+"threshold_iff":AGREE+lm("same minimum")+pr("threshold"),
    LM+"literal":LOWER+WALKALL,LM+"saving":UPPER+WALKALL+lm("total"),
    LM+"joint":SAVING+LOWER+lm("literal")+pr("failed_saving")+[KZ+"pruned"],
    LP+"product_bound":ls(LP,"grow extend_mem prior_gap one_budget free_count"),
    LP+"linear_bill":ls(LP,"rare moment fee_total power_crosses"),
    LP+"must_pass":[LP+"Independent",E+"IsIrreducibleCoveringSet"],
    LS+"factorial_bound":GAPS+IMAGES+ls(LS,"generator_cost Generates"),
    LS+"compare":COMPARISON,
    LS+"on_minimizers":COMPARISON+ls(LS,"compare")+fx("Fo.height_upper"),
    LS+"incidence":COMPARISON+ls(LS,"on_minimizers compare related_moves incidence_action label_forced cell_card")
        +ls(LP,"clear_iff contained")})
LPROOF=lm("leaves headers rectangle")+ls(LT,"visits rate")+ls(LS,"Generates images code Incidence")+\
    ls(LP,"placements free bill")+fx("centerVisits forkVisits Gc.test Gc.vote Gc.mark Gc.routed")+\
    pr("search travel runAt go gate")+rp("search test")+sv("search")
for n in lm("search minimum total test"):
    BAN[n]=BAN[PR+"search"]+LPROOF+["Nat.find"]
for n in lm("returns same threshold_iff minimum_iff"):
    BAN[n]=BAN[PR+"returns"]+ls(LP,"placements bill")+ls(LS,"Generates")
BAN[LM+"minimum_fc"]=BAN[PR+"minimum_fc"]+ls(LS,"Generates")
for n in lm("literal saving joint")+ls(LS,"compare on_minimizers incidence"):
    BAN[n]=BAN[PR+"live_saving"]
for n in ls(LP,"product_bound linear_bill must_pass")+ls(LS,"factorial_bound"):
    BAN[n]=[A,F+"ii"]+lm("search total saving joint")+pr("search live_saving")+ls(KZ,"rate exterior")
for n in pr("search minimum")+sv("search minimum")+[A,KZ+"rate"]:
    BAN[n]=BAN[n]+lm("minimum total search")+ls(LP,"placements")+ls(LS,"Generates")

# Distinguish the proof-only census from the traversal and count the
# complements of the two detected hits on precisely the scanned lists.
LQ=LM+"Census."
LW=LM+"Point."
LEDGER=ls(LQ,"calls heightCalls walkCalls branchCalls Exact calls_exact walk_exact height_exact "
    "branch_exact gate_exact gate_inside")+lm("test search test_votes same")+pr("gate_count denials")
TWO=ls(LW,"records mem_records records_card bound occurs seen seen_spec afterFirst")
TRANS=ls(LQ,"shadow_live shadow_small shadow_pay inherits shadow")+sv("live_compare level_small charged_pay")+\
    [KS+"paid",KZ+"realize",SH+"short_exists"]
MUST.update({
    LQ+"calls_exact":LEDGER[0:5]+LEDGER[6:]+ls(LO,"gate_cost runAt_eq"),
    LQ+"mark_sum":LEDGER+WALKALL,
    LQ+"outside":LEDGER+ls(LQ,"inside includeAll shadow observed"),
    LQ+"reads":ls(LW,"seek_eq second_eq recover seen afterFirst")+ls(LQ,"observed includeAll calls")+fx("Ga.seek Ga.second"),
    LQ+"saving":LEDGER+TWO+TRANS+ls(LQ,"paid inside loss_budget losses observed includeAll "
        "failed_live count included win_mem")+[PR+"failed_saving"]})
for n in ls(LQ,"calls_exact mark_sum outside reads saving"):
    BAN[n]=BAN[PR+"live_saving"]
CENSUS=ls(LQ,"calls shadow losses observed includeAll")+ls(LW,"seen records recover")
for n in lm("search minimum total test")+pr("search minimum")+sv("search minimum"):
    BAN[n]=BAN[n]+CENSUS
BAN[LQ+"reads"]=BAN[LQ+"reads"]+fx("hitSet")

# Shared routes can overlap. Count each ordered pair exactly once.
MUST={n:list(dict.fromkeys(paths)) for n,paths in MUST.items()}
BAN={n:list(dict.fromkeys(paths)) for n,paths in BAN.items()}

def reach(adj,src):
    prev={i:None for i in src}
    q=deque(src)
    while q:
        i=q.popleft()
        for j in adj[i]:
            if j not in prev:
                prev[j]=i
                q.append(j)
    return prev

def compact(p,dst):
    with p.open('rb') as src,dst.open('wb') as out,gzip.GzipFile(
        filename='',fileobj=out,mode='wb',compresslevel=5,mtime=0) as g:
        for buf in iter(lambda:src.read(1<<20),b''):
            g.write(buf)

def exclusions(index,ban):
    need(set(ban)<=set(MUST),'exclusion without a graph traversal')
    absent={q for targets in ban.values() for q in targets if q not in index}
    need(not absent,'unknown exclusion '+repr(sorted(absent)))
    for n,targets in ban.items():
        need(set(targets).isdisjoint(MUST[n]),'required and excluded '+n)

def graph(folder,log,save,aux):
    src=Path(folder)
    names=[]; module=[]; kind=[]
    index={}
    with (src/'nodes.tsv').open() as f:
        need(next(f).strip()=='name\tmodule\tkind\tlevels','node header')
        for s in f:
            n,m,t,z=s.rstrip('\n').split('\t')
            need(n not in index,'duplicate name '+n)
            need(m and t and z.isdecimal(),'invalid node')
            need(not m.startswith(('FormalConjectures','UpstreamCheck')),'external import '+m)
            index[n]=len(names)
            names.append(n);module.append(m);kind.append(t)
    need(not set(aux).intersection(names),'compiler-only definition used')
    same([n for n,t in zip(names,kind) if t=='postulate'],ALLOWED,'graph axioms')
    pins=roots()
    for n,(t,m) in pins.items():
        i=index.get(n)
        need(i is not None and kind[i]==t and module[i]==m,'root missing or changed '+n)
    same(set(module)&modules_set,modules_set,'graph modules')
    exclusions(index,BAN)
    from audit import altered_test
    altered_test(lambda:exclusions(index,{next(iter(BAN)):['__missing__.probe']}),
                 'unknown excluded dependency','unknown exclusion')
    adj=[[] for n in names]
    rev=[[] for n in names]
    edges=0
    with (src/'edges.tsv').open() as f:
        need(next(f).strip()=='from\trole\tto','edges header')
        for s in f:
            a,r,b=s.rstrip('\n').split('\t')
            i,j=index[a],index[b]
            need(r in ('type','value','nat-literal','str-literal','recursor','rule',
                       'rule-constructor','constructor','inductive','group','quotient'),'bad role '+r)
            adj[i].append(j)
            rev[j].append(i)
            edges+=1
    need(len(reach(adj,[index[n] for n in pins]))==len(names),'unreachable nodes')
    raw=Path(log).read_text()
    need(raw.startswith(f'GRAPH roots={len(pins)} declarations={len(names)} references={edges} postulates='),
         'unexpected graph sizes')
    same(re.findall('^REPLAYED (.+)$',raw,re.M),pins,'fresh replay')
    need(raw.endswith(f'VALID {PROOF}\nREJECTED {PROOF} declTypeMismatch\nREJECTED {PROOF} appTypeMismatch\n'
                      f'FRESH OK roots={len(pins)} declarations={len(names)}\n'),'final replay controls')
    out={'roots':len(pins),'declarations':len(names),'references':edges,
        'local':sum(m in modules_set for m in module),'kinds':Counter(kind),
        'modules':len(set(module)),'required':{},'excluded':BAN,'consumers':{}}
    def path(prev,i):
        p=[]
        while i is not None:
            p.append(names[i]);i=prev[i]
        return p[::-1]
    errors=[]
    for n,targets in MUST.items():
        prev=reach(adj,[index[n]])
        paths={}
        for q in targets:
            if index.get(q) not in prev:
                errors.append('missing '+q+' from '+n)
            else: paths[q]=path(prev,index[q])
        for q in BAN.get(n,[]):
            if index[q] in prev:
                errors.append('unexpected '+' -> '.join(path(prev,index[q])))
        out['required'][n]={'size':len(prev),'paths':paths}
    prohibited={t for v in BAN.values() for t in v}
    required={t for v in MUST.values() for t in v}
    for q in sorted((required|prohibited) & set(index)):
        uses=reach(rev,[index[q]])
        out['consumers'][q]=sorted(n for n in MUST if index[n] in uses)
    for n,targets in MUST.items():
        for q in targets:
            if n not in out['consumers'].get(q,[]):errors.append('missing reverse path '+q+' to '+n)
    for n,targets in BAN.items():
        for q in targets:
            if n in out['consumers'][q]:errors.append('forbidden reverse path '+q+' to '+n)
    save.mkdir(parents=True,exist_ok=True)
    for f in ('nodes.tsv','edges.tsv'):
        compact(src/f,save/(f+'.gz'))
    out['hashes']={f:sha(save/(f+'.gz')) for f in ('nodes.tsv','edges.tsv')}
    out['problems']=errors
    write(save/'paths.json',out)
    need(not errors,'\n'.join(errors))
    print('GRAPH OK',len(pins),'roots,',len(names),'declarations,',edges,'arcs, both directions.')
    return {n:k for n,k in zip(names,kind)}
