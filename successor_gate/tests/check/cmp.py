import json; R=json.load(open('locked_main.json'))
for w,o in R['test3'].items():
    print('WIDTH',w,'counted',o['counted'],'refused clean',o['refused_clean'])
    for b in ('equal','one level behind'):
        h=o[b]['hardest']; l=o[b]['plain']; print('  ',b,h['recipe'],h['real'],h['planted'],h['gamma'],[h['lower'],h['upper']],h['verdict'],'| L1',l['planted'],l['gamma'],[l['lower'],l['upper']],l['verdict'],'| miss',o[b]['missed_real'],o[b]['missed_planted'],'99: %.1e'%o[b]['full_set_of_99'])
    print('   fixed',o['fixed'],'| inside miss',o['others']['inside']['missed_planted'],'all miss',o['others']['all']['missed_planted'])
