"""Freeze edited declarations by module with independent entry targets. Never silently add sorry."""
import sys,hashlib,re,json
from pathlib import Path
HOME=Path(__file__).resolve().parents[1]; L=HOME/'lean'; check=HOME/'check'
def sha(x):return hashlib.sha256(x.read_bytes()).hexdigest()
MANDATORY = {
 'ListBits':'Four.list_bound Four.listed Four.height_list',
 'Strong':'Four.strong_hit Four.strong_agree Four.extension Four.unique_strong Four.decisive Four.no_sharp Four.reset_sharp',
 'Slide':'Four.interpolate_score Four.attained_list Four.fraction_ok Four.tie_world Four.list_margins Four.illegal_loss',
 'Choices':'Four.unique Four.from_choices Four.choices',
 'Ring':'Four.periodic Four.join_cycles Four.enum_mem Four.enum_nodup',
 'Graph':'Four.rows Four.legal_iff',
 'Logic':'Four.Rules.one Four.existence Four.isolated',
 'Incidence':'Four.minus_link Four.plus_link',
 'Order':'Four.number_rows Four.number_cols Four.label_inj Four.order_inj Four.consecutive Four.num_lt Four.sep',
 'Arc':'Four.arc_length Four.acute Four.mixed',
 'Tangents':'Four.point_norm Four.interpolation Four.deficit',
 'Spacing':'Four.separated Four.scales Four.g_closed',
 'Budget':'Four.drift_bounds Four.rival_score Four.rival_norm Four.budget',
 'Screen':'Four.actual Four.opening Four.screen',
 'Degree':'Four.row_degree Four.column_degree',
 'Correct':'Four.two_ok Four.compatible Four.needed Four.yes Four.no Four.reset',
 'Lists':'Four.adjusted Four.same_screen Four.binary_necessary Four.flip_loses',
 'Packets':'Four.query_packet Four.point_packet Four.price_int Four.rival_packet',
 'Four':'Four.height_query Four.height_center Four.height_rival Four.four_reduction',
 'FiveLists':'Tracks.world_score Tracks.peak Tracks.illegal Tracks.discrete',
 'FiveReview':'Tracks.list_screen Tracks.assignment_perm Tracks.perturb Tracks.scale_ok Tracks.exact_tie',
 'Anchor':'Tracks.lane_unique Tracks.crossed Tracks.onto_anchor Tracks.fibre_cost',
 'Optimum':'Tracks.group_count Tracks.value_high Tracks.enclose Tracks.optimal',
 'Reads':'Reads.Strategy.transcript Reads.charge Reads.lower Reads.cost_iff',
 'Prices':'Reads.price Reads.five_price Reads.four_price',
 'Radical':'Radical.compare_roots Radical.sum_value Radical.edge_iff Radical.coord_size Radical.expand',
 'Tracks':'Tracks.loc_inj Tracks.pair_structure Tracks.pair_graph Tracks.circle_off',
 'Circle':'Tracks.pole_norm Tracks.centre5_norm Tracks.loss_scale Tracks.numeric_gap',
 'Five':'Tracks.geom Tracks.screen Tracks.degree Tracks.degree_row Tracks.yes Tracks.no Tracks.reset',
 'FiveCode':'Tracks.packet_query Tracks.packet_centre Tracks.packet_rival Tracks.five_reduction',
 'Rival':'Tracks.balance Tracks.norm_rival Tracks.score_rival Tracks.all_needed Tracks.necessary Tracks.prefix_sat',
 'Pivot':'Model.needed_iff Model.prefix_mono',
 'Ranking':'Ranking.exact_batch Ranking.least_iff Ranking.floors_exist',
 'Body':'Body.transfer',
 'Boundary':'Body.sharp Body.normal_ray Body.corner',
 'Shape':'Shape.smooth_iff Shape.strict_iff',
 'Cap':'Caps.formula Caps.can_iff Caps.slice',
 'Conditional':'Model.test_iff',
 'Two':'Model.two_slots Model.active_assignment_iff Model.value_decomposition',
 'Promise':'Model.promised_matching Model.screen_keep',
 'Branch':'Model.prefix_matching Branch.assignment_iff Branch.number',
 'Relax':'Model.relaxed_screen Model.penalty_lower marginal',
 'CNF':'SAT.covered_iff SAT.degree_three SAT.consecutive',
 'Curve':'Frame.off Frame.gap_scale',
 'Six':'Frame.query_norm Frame.mixed Frame.inside Frame.outside',
 'Realize':'Frame.complete Frame.sound Frame.reset',
 'Reduction':'SAT.decision SAT.active_iff SAT.kills SAT.mustRead',
 'Encoding':'Frame.query_bits Frame.centre_bits Frame.target_bounds Frame.opp_bits',
 'Cubic':'Cubic.pivotal Cubic.thin_rows Cubic.three Cubic.cubic_decision',
 'Executable':'Cubic.query_correct Cubic.centre_correct Cubic.rival_correct',
 'Hardness':'Cubic.reduction Cubic.all_or_nothing Cubic.target_degree',
 'Adaptive':'Cubic.depth Cubic.every_winning_path Cubic.randomized Cubic.randomized_upper',
 'Setup':'Model.winner_edge'}
def plan():
 top=['MaxSim.lean','Contract.lean','Emit.lean','EmitFour.lean']
 assert sorted(p.name for p in L.glob('*.lean'))==sorted(top)
 assert sorted(p.stem for p in (L/'MaxSim').glob('*.lean'))==sorted(MANDATORY)
 res={'direct':{},'modules':{},'must':{},'decls':[]}
 for p in [L/'MaxSim.lean',*sorted((L/'MaxSim').glob('*.lean'))]:
    source=p.read_text(); stem=p.stem
    assert not re.search(r'\b(?:axiom|admit|sorry|sorryAx|unsafe|partial|native_decide|ofReduceBool|allowUnsafe|run_tac|run_cmd|set_option|implemented_by|extern|macro_rules)\b',source),p
    assert not re.search(r'(?m)^\s*#(?:eval|reduce|print|check)',source),p
    stack=[];names=[];deps=[]
    for k,s in enumerate(source.splitlines(),1):
        if s.startswith('namespace '):stack.append(s.split()[1])
        elif s.startswith('end '):assert stack.pop()==s.split()[1]
        elif s.startswith('import '):deps.append(s.split()[1])
        else:
            m=re.match(r'^(?:noncomputable )?(theorem|lemma|abbrev|def|structure|inductive|instance) ([^\s({:]+)',s)
            if m:
                name='.'.join([*stack,m[2]])
                assert name.startswith('MaxSim.')and name not in res['decls']
                names.append({'name':name,'line':k,'kind':m[1]})
                res['decls'].append(name)
    assert not stack
    own='MaxSim' if stem=='MaxSim'else'MaxSim.'+stem
    res['modules'][own]={'path':p.relative_to(L).as_posix(),'hash':sha(p),'decls':names,'imports':deps}
    for n in MANDATORY.get(stem,'').split():
        name='MaxSim.'+n
        assert any(t['kind']=='theorem'and t['name']==name for t in names),name
        res['must'][name]=own
 for k in ['Emit.lean','EmitFour.lean','Contract.lean','lean-toolchain']:
    res['direct'][k]=sha(L/k)
 return res
if __name__=='__main__':
 r=plan()
 if '--freeze'in sys.argv:
    with (check/'manifest.json').open('x')as f:json.dump(r,f,indent=1)
    with (check/'Axioms.lean').open('x')as f:
        print('import MaxSim',file=f)
        for name in r['decls']:print('#print axioms',name,file=f)
    with (check/'Types.lean').open('x')as f:
        print('import MaxSim\nset_option pp.universes true\nset_option pp.proofs false',file=f)
        for name in r['must']:print('#check @'+name,file=f)
 else:assert r==json.loads((check/'manifest.json').read_text())
 print('modules',len(r['modules']),'decls',len(r['decls']),'must',len(r['must']),
    'theorems',sum(x['kind']=='theorem' for t in r['modules'].values()for x in t['decls']))
