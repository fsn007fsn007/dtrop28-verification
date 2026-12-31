import json, urllib.request, urllib.parse, datetime, sys, time
Q = [
 '"[k]-Roman domination"', '"k-Roman domination"', '"[7]-Roman"', '"7-Roman domination"',
 'Roman domination & automat*', 'Roman domination & "transfer matrix"', 'Roman domination & "min-plus"',
 'Roman domination & tropical', 'Roman domination & caterpillar*', 'Roman domination & "dynamic programming" & tree*',
 'Roman domination & algorithm & tree*', '"triple Roman domination" & tree*', '"double Roman domination" & algorithm',
 'domination & "weighted automat*"', 'domination & "min-plus" & automat*', 'domination & tropical & automat*',
 '"min-plus automat*" & dimension', '"weighted automat*" & "minimal" & "state" & tropical', '"tropical rank" & Hankel',
 '"Barvinok rank"', '"fooling set" & tropical', '"fooling set" & "weighted automat*"',
 'domination & "Hankel matrix"', '"transfer matrix" & domination & tree*', 'Roman domination & pathwidth',
 '"Roman domination" & "clique-width"', '"spine" & "arm" & tree* & domination',
]
log = {'service': 'zbMATH Open API v1 (api.zbmath.org)', 'date_utc': datetime.datetime.utcnow().isoformat(timespec='seconds'), 'queries': []}
for q in Q:
    url = 'https://api.zbmath.org/v1/document/_search?' + urllib.parse.urlencode({'search_string': q, 'page': 0, 'results_per_page': 100})
    for attempt in range(3):
        try:
            d = json.load(urllib.request.urlopen(urllib.request.Request(url, headers={'User-Agent': 'literature-sweep/1.0'}), timeout=60)); break
        except urllib.error.HTTPError as e:
            if e.code == 404: d = {'result': [], 'status': {'nr_total_results': 0}}; break
            time.sleep(3)
        except Exception: time.sleep(3)
    else: d = {'error': 'failed'}
    items = []
    for it in d.get('result', []) or []:
        t = (it.get('title') or {}).get('title', '')
        src = (it.get('source') or {}).get('source', '') if isinstance(it.get('source'), dict) else ''
        items.append({'zbl': it.get('identifier'), 'year': it.get('year'), 'title': t,
                      'authors': [a['name'] for a in (it.get('contributors') or {}).get('authors', [])][:5], 'source': src})
    total = (d.get('status') or {}).get('nr_total_results', len(items))
    log['queries'].append({'query': q, 'total': total, 'results': items})
    print(f'{total:5}  {q}', flush=True); time.sleep(1)
json.dump(log, open('zbmath_sweep.json', 'w', encoding='utf8'), ensure_ascii=False, indent=1)
